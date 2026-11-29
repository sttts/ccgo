package main

import (
	"flag"
	"log"
	"mime"
	"net/http"
	"strings"
	"time"
)

func main() {
	dir := flag.String("dir", "dist", "static files")
	base := flag.String("base", "/ccgo/", "site path prefix")
	addr := flag.String("addr", "127.0.0.1:4173", "listen address")
	flag.Parse()
	prefix := "/" + strings.Trim(*base, "/") + "/"
	if prefix == "//" {
		prefix = "/"
	}
	mime.AddExtensionType(".wasm", "application/wasm")
	mux := http.NewServeMux()
	mux.Handle(prefix, http.StripPrefix(prefix, http.FileServer(http.Dir(*dir))))
	if prefix != "/" {
		mux.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) {
			if r.URL.Path == "/" {
				http.Redirect(w, r, prefix, http.StatusTemporaryRedirect)
			} else {
				http.NotFound(w, r)
			}
		})
	}
	log.Printf("Local: http://%s%s", *addr, prefix)
	server := &http.Server{Addr: *addr, Handler: mux, ReadHeaderTimeout: 5 * time.Second}
	log.Fatal(server.ListenAndServe())
}
