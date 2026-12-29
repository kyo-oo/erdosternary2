# Print comments/links/references/crossrefs of OEIS entries given by id, via the JSON API.
import sys, json, urllib.request
for id in sys.argv[1:]:
    url = "https://oeis.org/search?q=id:%s&fmt=json" % id
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (X11; Linux x86_64) research-bot"})
    d = json.load(urllib.request.urlopen(req, timeout=40))
    if not d: print(id, "NOT FOUND"); continue
    e = d[0]
    print("=== A%06d | %s" % (e["number"], e["name"]))
    print(" data:", e["data"][:120])
    for k in ["comment", "reference", "link", "xref", "formula", "example", "keyword"]:
        v = e.get(k)
        if v is None: continue
        v = v if isinstance(v, list) else [v]
        for x in v: print(" [%s] %s" % (k, x[:700]))
