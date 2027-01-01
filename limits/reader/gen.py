"""Random programs for the differential test: python3 -I gen.py OUT COUNT SEED"""
import pathlib, random, sys

out, count, seed = pathlib.Path(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])


class Gen:
    def __init__(self, rng, env, helpers, math=False):
        self.rng, self.env, self.helpers, self.math, self.fresh = rng, env, helpers, math, 0

    def pick(self, kind):
        names = [n for n, k in self.env if k == kind]
        return self.rng.choice(names) if names else None

    def leaf(self, kind):
        name = self.pick(kind)
        if name and self.rng.random() < 0.8:
            return name
        if kind == "I32":
            return self.rng.choice(["0", "1", "2", "5", "-1", "100", "2147483647", "-2147483648"])
        if kind == "Bool":
            return self.rng.choice(["true", "false"])
        return f"P {{ x: {self.leaf('I32')}, y: {self.leaf('Bool')} }}"

    def expr(self, kind, depth):
        r = self.rng.random()
        if depth <= 0 or r < 0.22:
            if kind != "P" and self.pick("P") and self.rng.random() < 0.3:
                return f"{self.pick('P')}.{'x' if kind == 'I32' else 'y'}"
            return self.leaf(kind)
        d = depth - 1
        if r < 0.47:
            return f"(if {self.expr('Bool', d)} then {self.expr(kind, d)} else {self.expr(kind, d)})"
        if r < 0.55:
            self.fresh += 1
            name, k = f"v{self.fresh}", self.rng.choice(["I32", "Bool", "P"])
            value = self.expr(k, d)
            self.env.append((name, k))
            body = self.expr(kind, d)
            self.env.pop()
            return f"(bind {name} = {value};\n {body})"
        if r < 0.62:
            fit = [h for h in self.helpers if h[2] == kind]
            if fit:
                name, params, _ = self.rng.choice(fit)
                return f"{name}({', '.join(self.expr(k, d) for k in params)})"
        if kind == "I32":
            return f"({self.expr('I32', d)} {self.rng.choice('+-')} {self.expr('I32', d)})"
        if kind == "P":
            return f"P {{ x: {self.expr('I32', d)}, y: {self.expr('Bool', d)} }}"
        choice = self.rng.randrange(6)
        if choice == 0:
            return f"(not {self.expr('Bool', d)})"
        if choice == 1:
            return f"({self.expr('Bool', d)} {self.rng.choice(['and', 'or', 'implies'])} {self.expr('Bool', d)})"
        if choice == 2:
            return f"({self.expr('P', d)} {self.rng.choice(['=', '!='])} {self.expr('P', d)})"
        if choice == 3 and self.math:
            # Unbounded numbers, only in contracts: the shape of the cart.
            def term():
                return (f"as_int(if {self.expr('Bool', d)} then {self.leaf('I32')} else "
                        f"{self.leaf('I32')})")
            return f"({term()} + {term()} {self.rng.choice(['<=', '=', '>'])} {term()} - {term()})"
        return f"({self.expr('I32', d)} {self.rng.choice(['<', '<=', '>', '>=', '=', '!='])} {self.expr('I32', d)})"


def function(rng, name, helpers, depth):
    params = [(f"a{i}", rng.choice(["I32", "I32", "Bool", "Bool", "P"])) for i in range(rng.randint(2, 4))]
    kind = rng.choice(["I32", "I32", "Bool", "P", "R"])
    env = list(params)
    body_gen = Gen(rng, env, helpers)
    text = f"fn {name}({', '.join(f'{n}: {k}' for n, k in params)}) -> "
    text += "Result<I32, Bad, Worse>" if kind == "R" else kind
    text += "\n"
    if rng.random() < 0.4:
        text += f"  requires r: {Gen(rng, list(params), []).expr('Bool', 2)};\n"
    clause_env = list(params) + ([] if kind == "R" else [("result", kind)])
    for i in range(rng.randint(1, 4)):
        g = Gen(rng, list(clause_env), [], math=True)
        if kind == "R":
            target = rng.choice(["error(Bad)", "error(Worse)", f"ok({g.expr('I32', 2)})"])
            clause = f"{g.expr('Bool', 2)} implies result = {target}"
        else:
            clause = g.expr("Bool", depth)
        text += f"  ensures c{i}: {clause};\n"
    if kind == "R":
        def result(d):
            if d <= 0 or rng.random() < 0.3:
                return rng.choice(["error(Bad)", "error(Worse)", f"ok({body_gen.expr('I32', 2)})"])
            return f"(if {body_gen.expr('Bool', 2)} then {result(d - 1)} else {result(d - 1)})"
        body = result(depth - 1)
        cases = [h for h in helpers if h[2] == "R"]
        if cases and rng.random() < 0.6:
            other, args, _ = rng.choice(cases)
            call = f"{other}({', '.join(body_gen.expr(k, 2) for k in args)})"
            env.append(("got", "I32"))
            ok = f"ok({body_gen.expr('I32', 2)})"
            env.pop()
            body = f"case {call} {{\n    ok(bind got) => {ok};\n    error(Bad) => {body};\n    error(Worse) => error(Worse);\n  }}"
    else:
        body = body_gen.expr(kind, depth)
    return text + "{\n  " + body + "\n}\n", (name, [k for _, k in params], kind)


for number in range(count):
    rng = random.Random(seed * 100000 + number)
    helpers, functions = [], []
    for i in range(rng.randint(1, 3)):
        text, signature = function(rng, f"f{i}", helpers, rng.randint(2, 3))
        helpers.append(signature)
        functions.append(text)
    folder = out / f"r{seed}_{number}"
    folder.mkdir(parents=True)
    (folder / "Random.pdl").write_text("module Random;\nrecord P { x: I32, y: Bool }\n" + "\n".join(functions))
