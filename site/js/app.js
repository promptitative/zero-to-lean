/* Zero to Lean: page behaviour. No framework, no tracking. */
(function () {
  "use strict";

  var D = window.ZTL;
  var V = window.ZTLViz;
  if (!D || !V) return;
  var meta = D.meta;
  var claims = D.claims;
  var findings = D.findings;
  var REPO = meta.repo;
  var byId = {};
  claims.forEach(function (c, i) { c._i = i; byId[c.id] = c; });
  var findingIds = {};
  findings.forEach(function (f) { findingIds[f.id] = true; });

  var reduced = window.matchMedia("(prefers-reduced-motion: reduce)").matches;
  var stacked = window.matchMedia("(max-width: 899px)");

  function $(id) { return document.getElementById(id); }
  function el(tag, cls, text) {
    var e = document.createElement(tag);
    if (cls) e.className = cls;
    if (text != null) e.textContent = text;
    return e;
  }
  function fmt(n) { return Number(n).toLocaleString("en-US"); }
  function srcUrl(c) { return REPO + "/blob/main/" + c.file + "#L" + c.line; }
  function chapterLong(n) {
    var name = V.chapterName(n, meta);
    return n > 0 && n < 15 ? "Chapter " + n + ", " + name : V.chapterShort(n);
  }
  function whereLine(c) {
    var parts = [chapterLong(c.chapter)];
    if (c.section && c.section !== V.chapterName(c.chapter, meta) && c.section !== V.chapterShort(c.chapter)) parts.push(c.section);
    return parts;
  }
  function setHash(h) {
    try { history.replaceState(null, "", h); } catch (e) { /* file:// in some browsers */ }
  }

  /* ---------- numbers from the ledger ---------- */
  var statMap = { claims: meta.claims, lines: meta.lines, theorems: meta.theorems, flaws: meta.flaws, major: meta.major, minor: meta.minor };
  document.querySelectorAll("[data-stat]").forEach(function (n) {
    var k = n.getAttribute("data-stat");
    if (k in statMap) n.textContent = fmt(statMap[k]);
  });
  document.querySelectorAll("[data-verdict]").forEach(function (n) {
    var k = n.getAttribute("data-verdict");
    if (k in meta.verdicts) n.textContent = fmt(meta.verdicts[k]);
  });
  var share = $("premise-share");
  if (share) share.textContent = Math.floor(100 * meta.verdicts.premise / meta.claims) + "%";

  /* ---------- tags ---------- */
  function glyph(kind) {
    var g = el("i", "m k-" + kind);
    g.setAttribute("aria-hidden", "true");
    return g;
  }
  function tagsFor(c, withKind) {
    var wrap = el("span", "tags");
    var t = el("span", "tag");
    t.appendChild(glyph(V.kindOf(c)));
    t.appendChild(document.createTextNode(c.verdict));
    wrap.appendChild(t);
    if (c.flaw) {
      wrap.appendChild(el("span", "tag tag-flaw", (c.minor ? "minor flaw: " : "major flaw: ") + c.flaw));
    }
    if (withKind) wrap.appendChild(el("span", "tag", c.kind));
    return wrap;
  }

  /* ---------- Lean snippet with light highlighting ---------- */
  function leanBlock(code) {
    var pre = el("pre", "lean");
    var codeEl = el("code");
    code.split(/(\bdef\b|\btheorem\b|\bProp\b|\bprop\b|\bverdict\b|¬)/).forEach(function (part) {
      if (!part) return;
      if (part === "¬") codeEl.appendChild(el("span", "neg", part));
      else if (/^(def|theorem|Prop|prop|verdict)$/.test(part)) codeEl.appendChild(el("span", "kw", part));
      else codeEl.appendChild(document.createTextNode(part));
    });
    pre.appendChild(codeEl);
    pre.tabIndex = 0;
    pre.setAttribute("aria-label", "Lean source");
    return pre;
  }

  /* ---------- the book ---------- */
  var book = $("book");
  var tip = $("tip");
  var panel = $("panel");
  if (!reduced) document.documentElement.classList.add("anim");
  V.renderBook(book, D, { interactive: true });
  V.renderLegend($("legend"), D);
  var marks = Array.prototype.slice.call(book.querySelectorAll("button.m"));
  var rows = Array.prototype.slice.call(book.querySelectorAll(".row"));
  var active = marks[0];
  if (active) active.tabIndex = 0;
  var selected = null;

  function showTip(m) {
    var c = byId[m.dataset.id];
    if (!c) return;
    tip.textContent = "";
    tip.appendChild(el("span", "tip-meta", V.chapterShort(c.chapter) + " · " + c.id));
    tip.appendChild(el("span", "tip-text", c.text));
    tip.appendChild(el("span", "tip-verdict", c.verdict + (c.flaw ? " · " + (c.minor ? "minor" : "major") + " flaw: " + c.flaw : "")));
    tip.hidden = false;
    var r = m.getBoundingClientRect();
    var tw = tip.offsetWidth, th = tip.offsetHeight;
    var x = Math.min(Math.max(8, r.left + r.width / 2 - tw / 2), window.innerWidth - tw - 8);
    var y = r.top - th - 10;
    if (y < 8) y = r.bottom + 10;
    tip.style.left = x + "px";
    tip.style.top = y + "px";
  }
  function hideTip() { tip.hidden = true; }

  function moveTo(m) {
    if (!m) return;
    if (active) active.tabIndex = -1;
    active = m;
    m.tabIndex = 0;
    m.focus();
  }

  function selectClaim(c, opts) {
    opts = opts || {};
    if (selected) selected.setAttribute("aria-pressed", "false");
    var m = marks[c._i];
    selected = m;
    if (m) {
      m.setAttribute("aria-pressed", "true");
      if (active) active.tabIndex = -1;
      active = m;
      m.tabIndex = 0;
    }
    renderPanel(c);
    if (opts.hash !== false) setHash("#c=" + encodeURIComponent(c.id));
  }

  function renderPanel(c) {
    panel.textContent = "";
    panel.classList.add("has-claim");
    var main = el("div", "panel-main");
    var metaLine = el("p", "panel-meta");
    whereLine(c).concat([c.id]).forEach(function (t) { metaLine.appendChild(el("span", null, t)); });
    main.appendChild(metaLine);
    main.appendChild(el("p", "panel-text", c.text));
    main.appendChild(tagsFor(c, true));
    panel.appendChild(main);
    var side = el("div", "panel-side");
    var r = el("div");
    r.appendChild(el("h4", null, "How it was read"));
    r.appendChild(el("p", null, c.reading));
    side.appendChild(r);
    if (c.note) {
      var n = el("div");
      n.appendChild(el("h4", null, "Note"));
      n.appendChild(el("p", null, c.note));
      side.appendChild(n);
    }
    var links = el("p");
    var a = el("a", null, "Lean source: " + c.file + ", line " + c.line);
    a.href = srcUrl(c);
    links.appendChild(a);
    if (findingIds[c.id]) {
      links.appendChild(document.createTextNode(" · "));
      var f = el("a", null, "Read the finding");
      f.href = "#f=" + encodeURIComponent(c.id);
      f.addEventListener("click", function (e) { e.preventDefault(); selectFinding(c.id, { scroll: true }); });
      links.appendChild(f);
    }
    side.appendChild(links);
    panel.appendChild(side);
  }

  book.addEventListener("pointerover", function (e) {
    var m = e.target.closest("button.m");
    if (m) showTip(m);
  });
  book.addEventListener("pointerleave", hideTip);
  book.addEventListener("focusin", function (e) {
    var m = e.target.closest("button.m");
    if (m) showTip(m);
  });
  book.addEventListener("focusout", hideTip);
  window.addEventListener("scroll", hideTip, { passive: true });
  book.addEventListener("click", function (e) {
    var m = e.target.closest("button.m");
    if (!m) return;
    var c = byId[m.dataset.id];
    if (c) selectClaim(c);
    if (e.pointerType === "touch" || e.pointerType === "pen") hideTip();
  });
  book.addEventListener("keydown", function (e) {
    var m = e.target.closest("button.m");
    if (!m) return;
    var i = Number(m.dataset.idx);
    var next = null;
    if (e.key === "ArrowRight") next = marks[i + 1];
    else if (e.key === "ArrowLeft") next = marks[i - 1];
    else if (e.key === "Home") next = marks[0];
    else if (e.key === "End") next = marks[marks.length - 1];
    else if (e.key === "ArrowDown" || e.key === "ArrowUp") {
      var row = m.closest(".row");
      var ri = rows.indexOf(row);
      var target = rows[ri + (e.key === "ArrowDown" ? 1 : -1)];
      if (target) {
        var pos = Array.prototype.indexOf.call(row.querySelectorAll("button.m"), m);
        var list = target.querySelectorAll("button.m");
        next = list[Math.min(pos, list.length - 1)];
      }
    } else if (e.key === "Escape") { hideTip(); return; }
    else return;
    e.preventDefault();
    moveTo(next);
  });

  /* ---------- findings: list and card ---------- */
  var flist = $("flist");
  var fcard = $("fcard");
  var fbtns = [];
  var currentFinding = -1;
  var groups = [];
  findings.forEach(function (f, i) {
    var g = groups.filter(function (x) { return x.name === f.group; })[0];
    if (!g) { g = { name: f.group, items: [] }; groups.push(g); }
    g.items.push(i);
  });
  groups.forEach(function (g, gi) {
    var wrap = el("div");
    var h = el("h3", "flist-group", g.name);
    h.id = "fgroup-" + gi;
    wrap.appendChild(h);
    var ol = el("ol");
    ol.setAttribute("aria-labelledby", h.id);
    g.items.forEach(function (i) {
      var li = el("li");
      var b = el("button", "fbtn");
      b.type = "button";
      b.setAttribute("aria-controls", "fcard");
      b.appendChild(el("span", "n", String(i + 1).padStart(2, "0")));
      b.appendChild(el("span", null, findings[i].title));
      b.addEventListener("click", function () {
        selectFinding(findings[i].id, { scroll: stacked.matches, focusCard: stacked.matches });
      });
      b.addEventListener("keydown", function (e) {
        var j = null;
        if (e.key === "ArrowDown") j = i + 1;
        else if (e.key === "ArrowUp") j = i - 1;
        else if (e.key === "Home") j = 0;
        else if (e.key === "End") j = findings.length - 1;
        if (j == null || j < 0 || j >= findings.length) return;
        e.preventDefault();
        fbtns[j].focus();
        selectFinding(findings[j].id, {});
      });
      fbtns[i] = b;
      li.appendChild(b);
      ol.appendChild(li);
    });
    wrap.appendChild(ol);
    flist.appendChild(wrap);
  });

  function step(label, cls) {
    var li = el("li", "step " + (cls || ""));
    li.appendChild(el("p", "step-label", label));
    return li;
  }

  function renderFinding(i) {
    var f = findings[i];
    var c = byId[f.id];
    fcard.textContent = "";
    fcard.setAttribute("aria-labelledby", "fcard-title");
    fcard.appendChild(el("p", "fcard-where", f.where));
    var h = el("h3", null, f.title);
    h.id = "fcard-title";
    fcard.appendChild(h);
    if (c) fcard.appendChild(tagsFor(c, false));
    var steps = el("ol", "steps");
    var s1 = step("The book says", "step-1");
    s1.appendChild(el("p", "says", f.says));
    steps.appendChild(s1);
    var s2 = step("The check it fails", "step-2");
    s2.appendChild(el("h4", "check-q", f.check));
    s2.appendChild(el("p", "why", f.why));
    steps.appendChild(s2);
    var s3 = step("What would make it true", "step-3");
    s3.appendChild(el("p", "fix", f.fix));
    steps.appendChild(s3);
    if (c) {
      var s4 = step("The proof", "step-4");
      if (D.lean && D.lean[f.id]) s4.appendChild(leanBlock(D.lean[f.id]));
      var a = el("a", "proof-link", "See the proof in Lean →");
      a.href = srcUrl(c);
      s4.appendChild(a);
      s4.appendChild(el("p", "lean-src", c.file + ", line " + c.line));
      steps.appendChild(s4);
    }
    fcard.appendChild(steps);
    var nav = el("div", "fnav");
    var prev = el("button", null, "← Previous finding");
    prev.type = "button";
    prev.disabled = i === 0;
    prev.addEventListener("click", function () { selectFinding(findings[i - 1].id, { focusCard: true }); });
    var next = el("button", null, "Next finding →");
    next.type = "button";
    next.disabled = i === findings.length - 1;
    next.addEventListener("click", function () { selectFinding(findings[i + 1].id, { focusCard: true }); });
    nav.appendChild(prev);
    nav.appendChild(next);
    fcard.appendChild(nav);
  }

  function selectFinding(id, opts) {
    opts = opts || {};
    var i = findings.findIndex(function (f) { return f.id === id; });
    if (i < 0) return;
    if (currentFinding >= 0) fbtns[currentFinding].removeAttribute("aria-current");
    currentFinding = i;
    fbtns[i].setAttribute("aria-current", "true");
    renderFinding(i);
    if (opts.hash !== false) setHash("#f=" + encodeURIComponent(id));
    if (opts.scroll) {
      var target = stacked.matches ? fcard : $("findings");
      target.scrollIntoView({ block: "start", behavior: reduced ? "auto" : "smooth" });
    }
    if (opts.focusCard) fcard.focus({ preventScroll: !opts.scroll && !stacked.matches });
  }

  /* ---------- explorer ---------- */
  var fChapter = $("f-chapter"), fVerdict = $("f-verdict"), fFlaws = $("f-flaws"),
    fMinor = $("f-minor"), fQ = $("f-q"), list = $("claims-list"), more = $("more"), count = $("count");
  var chapterNums = [];
  claims.forEach(function (c) { if (chapterNums.indexOf(c.chapter) < 0) chapterNums.push(c.chapter); });
  chapterNums.sort(function (a, b) { return a - b; }).forEach(function (n) {
    var o = el("option", null, n > 0 && n < 15 ? n + ". " + V.chapterName(n, meta) : V.chapterShort(n));
    o.value = String(n);
    fChapter.appendChild(o);
  });
  ["proved", "computed", "witnessed", "repaired", "refuted", "premise"].forEach(function (v) {
    var o = el("option", null, v + " (" + fmt(meta.verdicts[v] || 0) + ")");
    o.value = v;
    fVerdict.appendChild(o);
  });
  claims.forEach(function (c) {
    c._hay = [c.id, c.text, c.reading, c.note, c.section, c.flaw || "", c.kind, c.verdict].join(" \u0000 ").toLowerCase();
  });

  // Rows render in pages so the list stays fast and the sections below stay in reach.
  var FIRST = 30, PAGE = 60;
  var shown = [];
  var rendered = 0;
  var terms = [];

  function highlight(text) {
    var frag = document.createDocumentFragment();
    if (!terms.length) { frag.appendChild(document.createTextNode(text)); return frag; }
    var re = new RegExp("(" + terms.map(function (t) { return t.replace(/[.*+?^${}()|[\]\\]/g, "\\$&"); }).join("|") + ")", "gi");
    text.split(re).forEach(function (part, k) {
      if (!part) return;
      frag.appendChild(k % 2 ? el("mark", null, part) : document.createTextNode(part));
    });
    return frag;
  }

  function claimRow(c) {
    var li = el("li", "claim");
    li.id = "claim-" + c.id;
    var d = el("details");
    var s = el("summary");
    s.appendChild(glyph(V.kindOf(c)));
    var mid = el("span");
    mid.appendChild(el("span", "claim-id", V.chapterShort(c.chapter) + " · " + c.id));
    var t = el("span", "claim-text");
    t.appendChild(highlight(c.text));
    mid.appendChild(t);
    s.appendChild(mid);
    var tg = tagsFor(c, false);
    tg.className = "claim-tags";
    s.appendChild(tg);
    d.appendChild(s);
    d.addEventListener("toggle", function () {
      if (!d.open || d.querySelector(".claim-body")) return;
      var body = el("div", "claim-body");
      var meta1 = el("div");
      meta1.appendChild(el("h4", null, "Where"));
      meta1.appendChild(el("p", null, whereLine(c).concat(["a claim of kind " + c.kind]).join(" · ")));
      body.appendChild(meta1);
      var r = el("div");
      r.appendChild(el("h4", null, "How it was read"));
      r.appendChild(el("p", null, c.reading));
      body.appendChild(r);
      if (c.note) {
        var n = el("div");
        n.appendChild(el("h4", null, "Note"));
        n.appendChild(el("p", null, c.note));
        body.appendChild(n);
      }
      var p = el("p");
      var a = el("a", null, "Lean source: " + c.file + ", line " + c.line);
      a.href = srcUrl(c);
      p.appendChild(a);
      if (findingIds[c.id]) {
        p.appendChild(document.createTextNode(" · "));
        var f = el("a", null, "Read the finding");
        f.href = "#f=" + encodeURIComponent(c.id);
        f.addEventListener("click", function (e) { e.preventDefault(); selectFinding(c.id, { scroll: true }); });
        p.appendChild(f);
      }
      body.appendChild(p);
      d.appendChild(body);
    });
    li.appendChild(d);
    return li;
  }

  function renderMore() {
    var frag = document.createDocumentFragment();
    var end = Math.min(shown.length, rendered + (rendered ? PAGE : FIRST));
    for (var k = rendered; k < end; k++) frag.appendChild(claimRow(shown[k]));
    list.appendChild(frag);
    rendered = end;
    var left = shown.length - rendered;
    more.hidden = left <= 0;
    more.textContent = "Show " + Math.min(PAGE, left) + " more claims (" + fmt(left) + " left)";
  }

  function applyFilters() {
    var ch = fChapter.value, v = fVerdict.value, onlyFlaws = fFlaws.checked, minor = fMinor.checked;
    terms = fQ.value.trim().toLowerCase().split(/\s+/).filter(Boolean);
    shown = claims.filter(function (c) {
      if (ch !== "all" && String(c.chapter) !== ch) return false;
      if (v !== "all" && c.verdict !== v) return false;
      if (onlyFlaws && !c.flaw) return false;
      if (!minor && c.flaw && c.minor) return false;
      for (var k = 0; k < terms.length; k++) if (c._hay.indexOf(terms[k]) < 0) return false;
      return true;
    });
    list.textContent = "";
    rendered = 0;
    count.textContent = shown.length === claims.length ? fmt(claims.length) + " claims" :
      "Showing " + fmt(shown.length) + " of " + fmt(claims.length) + " claims";
    if (!shown.length) {
      var li = el("li", "empty", "No claim matches these filters. Clear the search or pick another chapter.");
      list.appendChild(li);
      more.hidden = true;
      return;
    }
    renderMore();
  }

  var qTimer = null;
  fQ.addEventListener("input", function () { clearTimeout(qTimer); qTimer = setTimeout(applyFilters, 120); });
  [fChapter, fVerdict, fFlaws, fMinor].forEach(function (x) { x.addEventListener("change", applyFilters); });
  $("filters").addEventListener("submit", function (e) { e.preventDefault(); });
  $("filters").addEventListener("reset", function () { setTimeout(applyFilters, 0); });
  more.addEventListener("click", function () {
    var first = rendered;
    renderMore();
    var row = list.children[first];
    var sum = row && row.querySelector("summary");
    if (sum) sum.focus({ preventScroll: true });
  });
  applyFilters();

  /* ---------- deep links: #f=<finding id>, #c=<claim id> ---------- */
  function route(initial) {
    var h = decodeURIComponent(location.hash.slice(1));
    if (h.indexOf("f=") === 0 && findingIds[h.slice(2)]) {
      selectFinding(h.slice(2), { hash: false, scroll: true });
      return true;
    }
    if (h.indexOf("c=") === 0 && byId[h.slice(2)]) {
      selectClaim(byId[h.slice(2)], { hash: false });
      document.querySelector(".viz").scrollIntoView({ block: "start" });
      return true;
    }
    if (initial) selectFinding(findings[0].id, { hash: false });
    return false;
  }
  route(true);
  window.addEventListener("hashchange", function () { route(false); });
})();
