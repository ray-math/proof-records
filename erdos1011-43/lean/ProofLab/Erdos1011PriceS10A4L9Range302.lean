import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range302Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range302Table : List Erdos1011PriceWitness := [
  ⟨302, 2, 8, 8, 40⟩,
  ⟨302, 4, 8, 8, 40⟩,
  ⟨302, 8, 8, 8, 40⟩,
  ⟨302, 10, 8, 8, 64⟩,
  ⟨302, 32, 8, 6, 40⟩,
  ⟨302, 34, 8, 8, 64⟩,
  ⟨302, 36, 6, 8, 62⟩,
  ⟨302, 40, 8, 8, 64⟩,
  ⟨302, 42, 8, 8, 72⟩,
  ⟨302, 256, 8, 6, 40⟩,
  ⟨302, 258, 8, 8, 64⟩,
  ⟨302, 260, 6, 8, 62⟩,
  ⟨302, 264, 8, 8, 64⟩,
  ⟨302, 266, 8, 8, 72⟩,
  ⟨302, 288, 8, 6, 64⟩,
  ⟨302, 290, 8, 8, 72⟩,
  ⟨302, 292, 6, 8, 68⟩,
  ⟨302, 296, 8, 8, 72⟩,
  ⟨302, 298, 8, 8, 64⟩,
  ⟨303, 1, 6, 8, 48⟩,
  ⟨303, 2, 6, 8, 48⟩,
  ⟨303, 4, 6, 8, 48⟩,
  ⟨303, 5, 6, 8, 70⟩,
  ⟨303, 8, 8, 6, 46⟩,
  ⟨303, 9, 6, 8, 74⟩,
  ⟨303, 10, 6, 8, 74⟩,
  ⟨303, 32, 8, 4, 46⟩,
  ⟨303, 33, 6, 8, 74⟩,
  ⟨303, 34, 6, 8, 74⟩,
  ⟨303, 36, 6, 8, 74⟩,
  ⟨303, 37, 6, 8, 84⟩,
  ⟨303, 40, 6, 6, 76⟩,
  ⟨303, 41, 6, 8, 88⟩,
  ⟨303, 42, 6, 8, 88⟩,
  ⟨303, 256, 8, 6, 48⟩,
  ⟨303, 258, 6, 8, 72⟩,
  ⟨303, 260, 6, 8, 72⟩,
  ⟨303, 264, 6, 6, 76⟩,
  ⟨303, 266, 6, 8, 86⟩,
  ⟨303, 288, 6, 6, 74⟩,
  ⟨303, 290, 6, 8, 86⟩,
  ⟨303, 292, 6, 8, 86⟩,
  ⟨303, 296, 6, 8, 90⟩,
  ⟨303, 298, 6, 8, 88⟩,
  ⟨304, 16, 8, 8, 24⟩,
  ⟨304, 32, 8, 8, 24⟩,
  ⟨304, 256, 8, 8, 24⟩,
  ⟨304, 272, 8, 8, 32⟩,
  ⟨304, 288, 8, 8, 32⟩,
  ⟨305, 1, 8, 8, 32⟩,
  ⟨305, 16, 8, 8, 32⟩,
  ⟨305, 17, 8, 8, 48⟩,
  ⟨305, 32, 8, 8, 32⟩,
  ⟨305, 33, 8, 8, 48⟩,
  ⟨305, 256, 8, 8, 32⟩,
  ⟨305, 272, 8, 8, 48⟩,
  ⟨305, 288, 8, 8, 48⟩,
  ⟨306, 2, 8, 8, 32⟩,
  ⟨306, 16, 8, 8, 32⟩,
  ⟨306, 18, 8, 8, 48⟩,
  ⟨306, 32, 8, 8, 32⟩,
  ⟨306, 34, 8, 8, 48⟩,
  ⟨306, 256, 8, 8, 32⟩,
  ⟨306, 258, 8, 8, 48⟩,
  ⟨306, 272, 8, 8, 48⟩,
  ⟨306, 274, 8, 8, 48⟩,
  ⟨306, 288, 8, 8, 48⟩,
  ⟨306, 290, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L9Range302Keys : erdos1011PriceS10A4L9Range302Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range302Domain 302 5 := by decide +kernel

theorem erdos1011PriceS10A4L9Range302Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range302Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range302 {R J : Nat}
    (hR : 302 ≤ R ∧ R < 307) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range302Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range302Keys erdos1011PriceS10A4L9Range302Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range302
