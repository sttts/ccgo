// Package lsp exposes the ccgo checker over JSON-RPC, both over stdio and in WASM.
package lsp

import "encoding/json"

type Position struct {
	Line      int `json:"line"`
	Character int `json:"character"`
}

type Range struct {
	Start Position `json:"start"`
	End   Position `json:"end"`
}

type Location struct {
	URI   string `json:"uri"`
	Range Range  `json:"range"`
}

type Diagnostic struct {
	Range              Range                `json:"range"`
	Severity           int                  `json:"severity"`
	Code               string               `json:"code"`
	Source             string               `json:"source"`
	Message            string               `json:"message"`
	RelatedInformation []RelatedInformation `json:"relatedInformation,omitempty"`
	Action             string               `json:"action,omitempty"`
}

type RelatedInformation struct {
	Location Location `json:"location"`
	Message  string   `json:"message"`
	Code     string   `json:"code,omitempty"`
	Action   string   `json:"action,omitempty"`
}

type Binding struct {
	Name       string `json:"name"`
	Type       string `json:"type"`
	Status     string `json:"status"`
	TypeStatus string `json:"typeStatus"`
	Local      bool   `json:"local"`
	Range      Range  `json:"range"`
	URI        string `json:"uri,omitempty"`
}

type Goal struct {
	ID       uint64    `json:"id,omitempty"`
	Label    string    `json:"label,omitempty"`
	Range    Range     `json:"range"`
	Expected string    `json:"expected"`
	Context  []Binding `json:"context"`
}

type ProofState struct {
	URI     string `json:"uri"`
	Version int    `json:"version"`
	Phase   string `json:"phase"`
	Range   Range  `json:"range"`
	Goals   []Goal `json:"goals"`
}

type Selection struct {
	Range  Range  `json:"range"`
	Type   string `json:"type"`
	Status string `json:"status"`
	Goal   bool   `json:"goal"`
}

type Inspection struct {
	URI               string             `json:"uri"`
	Version           int                `json:"version"`
	Status            string             `json:"status"`
	Selection         *Selection         `json:"selection"`
	Context           []Binding          `json:"context"`
	Goals             []Goal             `json:"goals"`
	Errors            int                `json:"errors"`
	CheckMillis       float64            `json:"checkMillis"`
	PendingImports    int                `json:"pendingImports"`
	ContextGroups     []ContextGroup     `json:"contextGroups"`
	CheckedRanges     []Range            `json:"checkedRanges"`
	CheckedLines      []int              `json:"checkedLines"`
	EvaluationTargets []EvaluationTarget `json:"evaluationTargets"`
	Outputs           []Evaluation       `json:"outputs"`
	Evaluable         bool               `json:"evaluable"`
	ProofState        *ProofState        `json:"proofState,omitempty"`
}

type ContextGroup struct {
	ID        string     `json:"id"`
	Kind      string     `json:"kind"`
	Label     string     `json:"label"`
	Bindings  []Binding  `json:"bindings"`
	Files     []Location `json:"files"`
	Status    string     `json:"status,omitempty"`
	Available bool       `json:"available"`
	Message   string     `json:"message,omitempty"`
}

type Completion struct {
	Label            string `json:"label"`
	Kind             int    `json:"kind"`
	Detail           string `json:"detail,omitempty"`
	SortText         string `json:"sortText"`
	FilterText       string `json:"filterText,omitempty"`
	InsertTextFormat int    `json:"insertTextFormat"`
	TextEdit         struct {
		Range   Range  `json:"range"`
		NewText string `json:"newText"`
	} `json:"textEdit"`
}

type rpcError struct {
	Code    int    `json:"code"`
	Message string `json:"message"`
}

func (e *rpcError) Error() string { return e.Message }

func invalid(message string) error {
	return &rpcError{Code: -32602, Message: message}
}

func message(value any) json.RawMessage {
	encoded, err := json.Marshal(value)
	if err != nil {
		panic(err)
	}
	return encoded
}

func notification(method string, params any) json.RawMessage {
	return message(map[string]any{"jsonrpc": "2.0", "method": method, "params": params})
}

func response(id json.RawMessage, value any, err error) json.RawMessage {
	result := map[string]any{"jsonrpc": "2.0", "id": id}
	if err == nil {
		result["result"] = value
	} else if failure, ok := err.(*rpcError); ok {
		result["error"] = failure
	} else {
		result["error"] = &rpcError{Code: -32603, Message: err.Error()}
	}
	return message(result)
}
