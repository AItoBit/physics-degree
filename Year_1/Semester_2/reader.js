// Optional study controls. All chapters and proofs also work without JavaScript.
(() => {
  const book = location.pathname.split("/").filter(s => s && s !== "index.html").pop();
  const title = document.querySelector("main h1, article h1") || document.querySelector("h1");
  if (!title || !document.querySelector(".code-box")) return;
  const bar = document.createElement("div");
  bar.className = "study-bar";
  const button = document.createElement("button");
  button.type = "button";
  const toggle = hidden => {
    document.body.classList.toggle("reading", hidden);
    button.textContent = hidden ? "Show Lean proofs" : "Hide Lean proofs";
    button.setAttribute("aria-pressed", String(hidden));
  };
  toggle(false);
  button.onclick = () => toggle(!document.body.classList.contains("reading"));
  const verify = document.createElement("a");
  verify.href = "Verification/";
  verify.textContent = "Verification";
  bar.append(button, verify);
  title.after(bar);
  const figures = {};
  if (!Object.hasOwn(figures, book)) return;
  const [url, description] = figures[book];
  const figure = document.createElement("figure");
  const caption = document.createElement("figcaption");
  const img = document.createElement("img");
  img.src = url;
  img.alt = description;
  caption.textContent = description;
  figure.className = "study-diagram";
  figure.append(img, caption);
  bar.after(figure);
})();
