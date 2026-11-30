import LeanUI.Render
import LeanUI.Server.Url
open LeanUI

def views : List (String × Html Unit) := [
  ("nul", el "div" #[.attr "title" "a\x00b"] #[text "x\x00y"]),
  ("style", el "style" #[] #[text "a > b { color: red }"]),
  ("attrname", el "div" #[.attr "x onmouseover=alert(1) y" "v"] #[text "hi"]),
  ("attrname2", el "div" #[.attr "a><img src=x onerror=window.__pwned=1 b" "v"] #[text "hi"]),
  ("tagname", el "img src=x onerror=window.__pwned=2" #[] #[]),
  ("text", el "div" #[.attr "data-a" "\"><script>window.__pwned=3</script>"] #[text "</div><script>window.__pwned=4</script>"]),
  ("textarea", el "textarea" #[] #[text "</textarea><img src=x onerror=window.__pwned=5>"]),
  ("script", el "script" #[] #[text "if (1 < 2) window.__ran = 1"]),
  ("title", el "title" #[] #[text "a < b & c"]),
  ("ff", el "div" #[] #[text "a\x0cb"]),
  ("bom", el "div" #[] #[text "\uFEFFa"])
]

def jsonStr (s : String) : String :=
  "\"" ++ s.foldl (fun acc c =>
    if c == '"' then acc ++ "\\\"" else if c == '\\' then acc ++ "\\\\"
    else if c.val < 0x20 || c.val == 0x7f then acc ++ "\\u" ++ String.ofList (Nat.toDigits 16 (c.val.toNat + 0x10000)).tail!
    else acc.push c) "" ++ "\""

def main : IO Unit := do
  IO.println "["
  let mut first := true
  for (n, v) in views do
    IO.println ((if first then "" else ",") ++ "{\"name\":" ++ jsonStr n ++ ",\"html\":" ++ jsonStr v.render ++ "}")
    first := false
  IO.println "]"
  -- path probes
  for p in ["/a/../b", "/a/%2e%2e/b", "/a/%2E%2e%2fb", "/a/..%5cb", "/a/%00", "/a/.%2e/b", "/a/...//b", "/a/%c0%ae%c0%ae/b", "/a/．．/b", "/C:/x"] do
    IO.eprintln s!"{p} => {repr (LeanUI.Server.Url.segments p |>.toOption)} {repr (match LeanUI.Server.Url.segments p with | .error e => some e | _ => none)}"
