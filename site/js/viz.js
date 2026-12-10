/* The book as marks: one mark per claim, one row per chapter, in book order.
   Shared by the site (interactive) and the social-image templates (static). */
(function () {
  "use strict";

  var SHORT = { 0: "Preface", 15: "Conclusion", 16: "Across chapters" };

  // Mark kinds, in legend order. Colour and height both carry the kind.
  var KINDS = [
    { key: "proved", label: "proved", group: "holds" },
    { key: "computed", label: "computed", group: "holds" },
    { key: "witnessed", label: "witnessed", group: "holds" },
    { key: "premise", label: "premise", group: "recorded" },
    { key: "minor", label: "minor flaw", group: "fails" },
    { key: "major", label: "major flaw", group: "fails" }
  ];

  function kindOf(c) {
    if (c.flaw || c.verdict === "repaired" || c.verdict === "refuted") return c.minor ? "minor" : "major";
    return c.verdict;
  }

  function chapterName(n, meta) {
    return (meta.chapters[String(n)] || "").replace(/^(Preface|Conclusion): /, "");
  }

  function chapterShort(n) {
    return SHORT[n] || "Chapter " + n;
  }

  function chapterTag(n) {
    return n === 0 ? "Pre" : n === 15 ? "Con" : n === 16 ? "×" : String(n);
  }

  function counts(claims) {
    var out = { proved: 0, computed: 0, witnessed: 0, premise: 0, minor: 0, major: 0 };
    claims.forEach(function (c) { out[kindOf(c)] += 1; });
    return out;
  }

  function byChapter(claims) {
    var rows = {};
    claims.forEach(function (c, i) {
      (rows[c.chapter] = rows[c.chapter] || []).push({ c: c, i: i });
    });
    return Object.keys(rows).map(Number).sort(function (a, b) { return a - b; })
      .map(function (n) { return { n: n, items: rows[n] }; });
  }

  function el(tag, cls, text) {
    var e = document.createElement(tag);
    if (cls) e.className = cls;
    if (text != null) e.textContent = text;
    return e;
  }

  /* Draw the book into `root`. opts.interactive makes each mark a button. */
  function renderBook(root, data, opts) {
    opts = opts || {};
    var meta = data.meta;
    root.textContent = "";
    root.classList.add("book");
    byChapter(data.claims).forEach(function (row) {
      var flaws = row.items.filter(function (it) { return it.c.flaw; }).length;
      var r = el("div", "row");
      r.dataset.chapter = row.n;
      var name = chapterName(row.n, meta);
      var label = el("span", "row-label");
      label.appendChild(el("span", "row-num", chapterTag(row.n)));
      label.appendChild(el("span", "row-title", row.n === 0 || row.n === 15 ? chapterShort(row.n) : name));
      if (opts.interactive) {
        r.setAttribute("role", "group");
        r.setAttribute("aria-label", chapterShort(row.n) + (row.n > 0 && row.n < 15 ? ", " + name : "") +
          ": " + row.items.length + " claims, " + flaws + (flaws === 1 ? " flaw" : " flaws"));
        label.setAttribute("aria-hidden", "true");
      }
      r.appendChild(label);
      var marks = el("span", "row-marks");
      row.items.forEach(function (it) {
        var k = kindOf(it.c);
        var m = el(opts.interactive ? "button" : "i", "m k-" + k);
        m.style.setProperty("--i", it.i);
        if (opts.interactive) {
          m.type = "button";
          m.tabIndex = -1;
          m.dataset.id = it.c.id;
          m.dataset.idx = it.i;
          m.setAttribute("aria-label", chapterShort(row.n) + ", " + it.c.text + " Verdict: " +
            it.c.verdict + (it.c.flaw ? ", " + (it.c.minor ? "minor" : "major") + " flaw: " + it.c.flaw : "") + ".");
        }
        marks.appendChild(m);
      });
      r.appendChild(marks);
      root.appendChild(r);
    });
    return root;
  }

  /* Legend that mirrors the marks exactly. */
  function renderLegend(root, data, opts) {
    opts = opts || {};
    var n = counts(data.claims);
    root.textContent = "";
    root.classList.add("legend");
    var groups = [
      { key: "holds", label: "Holds" },
      { key: "recorded", label: "Not checked" },
      { key: "fails", label: "Fails as stated" }
    ];
    groups.forEach(function (g) {
      var wrap = el("div", "legend-group");
      if (!opts.compact) wrap.appendChild(el("span", "legend-head", g.label));
      var list = el("ul", "legend-items");
      KINDS.filter(function (k) { return k.group === g.key; }).forEach(function (k) {
        var li = el("li", "legend-item");
        var sw = el("i", "m k-" + k.key);
        sw.setAttribute("aria-hidden", "true");
        li.appendChild(sw);
        li.appendChild(el("span", "legend-label", k.label));
        if (opts.counts !== false) li.appendChild(el("span", "legend-count", String(n[k.key])));
        list.appendChild(li);
      });
      wrap.appendChild(list);
      root.appendChild(wrap);
    });
    return root;
  }

  window.ZTLViz = {
    KINDS: KINDS,
    kindOf: kindOf,
    counts: counts,
    chapterName: chapterName,
    chapterShort: chapterShort,
    renderBook: renderBook,
    renderLegend: renderLegend
  };
})();
