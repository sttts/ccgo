// Package core represents resolved functional terms and their conversion rules.
// Source statements belong to parser; assignments and imperative blocks cannot
// implement Term. Elaboration may use holes and metas, which a completed kernel
// judgment must reject until every obligation has been resolved.
package core
