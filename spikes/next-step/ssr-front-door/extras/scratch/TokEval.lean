import LeanUI.Proofs.Tokenizer
import LeanUI.Render
open LeanUI LeanUI.Proofs.Tokenizer

def show1 (s : String) : String := reprStr (tokenize s.toList)
#eval show1 "<div class=\"a&amp;b\" hidden>x&lt;y<!--t--><br></div>"
#eval show1 "<div a><img src=x onerror=window.__pwned=1 b=\"v\">hi</div>"
#eval show1 "<p>a\rb"
#eval show1 "<script>x"
#eval show1 "<a x=\"1\" x=\"2\">"
#eval show1 "<A HREF=\"X\">"
#eval show1 ((el "div" #[.attr "title" "a\"b<c>&\r", .prop "checked" (.bool true), .prop "value" (.str "v")] #[text "a", text "", text "b", el "br", el "pre" #[] #[text "\nx"]] : Html Unit).render)
