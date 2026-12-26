import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range302Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range302Table : List Erdos1011PriceWitness := [
  ⟨302, 2, 8, 8, 40⟩,
  ⟨302, 4, 8, 8, 40⟩,
  ⟨302, 8, 8, 8, 40⟩,
  ⟨302, 10, 8, 8, 64⟩,
  ⟨302, 32, 8, 8, 40⟩,
  ⟨302, 34, 8, 8, 64⟩,
  ⟨302, 36, 8, 8, 64⟩,
  ⟨302, 40, 8, 8, 64⟩,
  ⟨302, 42, 8, 8, 72⟩,
  ⟨302, 256, 8, 8, 40⟩,
  ⟨302, 258, 8, 8, 64⟩,
  ⟨302, 260, 8, 8, 64⟩,
  ⟨302, 264, 8, 8, 64⟩,
  ⟨302, 266, 8, 8, 72⟩,
  ⟨302, 288, 8, 8, 64⟩,
  ⟨302, 290, 8, 8, 72⟩,
  ⟨302, 292, 8, 8, 72⟩,
  ⟨302, 296, 8, 8, 72⟩,
  ⟨302, 298, 8, 8, 64⟩,
  ⟨303, 1, 8, 6, 48⟩,
  ⟨303, 2, 8, 8, 48⟩,
  ⟨303, 4, 8, 8, 48⟩,
  ⟨303, 5, 8, 8, 80⟩,
  ⟨303, 8, 8, 6, 48⟩,
  ⟨303, 9, 8, 8, 80⟩,
  ⟨303, 10, 8, 8, 80⟩,
  ⟨303, 32, 8, 8, 48⟩,
  ⟨303, 33, 8, 8, 80⟩,
  ⟨303, 34, 8, 8, 80⟩,
  ⟨303, 36, 8, 8, 80⟩,
  ⟨303, 37, 6, 8, 96⟩,
  ⟨303, 40, 8, 8, 80⟩,
  ⟨303, 41, 8, 8, 96⟩,
  ⟨303, 42, 6, 8, 96⟩,
  ⟨303, 256, 8, 8, 48⟩,
  ⟨303, 257, 8, 8, 80⟩,
  ⟨303, 258, 8, 8, 80⟩,
  ⟨303, 260, 8, 8, 80⟩,
  ⟨303, 261, 6, 8, 96⟩,
  ⟨303, 264, 8, 8, 80⟩,
  ⟨303, 265, 8, 8, 96⟩,
  ⟨303, 266, 6, 8, 96⟩,
  ⟨303, 288, 8, 8, 80⟩,
  ⟨303, 289, 6, 8, 96⟩,
  ⟨303, 290, 6, 8, 90⟩,
  ⟨303, 292, 6, 8, 90⟩,
  ⟨303, 293, 6, 8, 90⟩,
  ⟨303, 296, 6, 8, 96⟩,
  ⟨303, 297, 6, 8, 96⟩,
  ⟨303, 298, 6, 8, 90⟩,
  ⟨304, 16, 8, 8, 24⟩,
  ⟨304, 32, 8, 8, 24⟩,
  ⟨304, 48, 8, 8, 32⟩,
  ⟨304, 256, 8, 8, 24⟩,
  ⟨304, 272, 8, 8, 32⟩,
  ⟨304, 288, 8, 8, 32⟩,
  ⟨304, 304, 0, 8, 24⟩,
  ⟨305, 1, 8, 8, 32⟩,
  ⟨305, 16, 8, 8, 32⟩,
  ⟨305, 32, 8, 8, 32⟩,
  ⟨305, 33, 8, 8, 48⟩,
  ⟨305, 48, 8, 8, 48⟩,
  ⟨305, 256, 8, 8, 32⟩,
  ⟨305, 257, 8, 8, 48⟩,
  ⟨305, 272, 8, 8, 48⟩,
  ⟨305, 288, 8, 8, 48⟩,
  ⟨305, 289, 8, 8, 48⟩,
  ⟨305, 304, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L5Range302Keys : erdos1011PriceS10A4L5Range302Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range302Domain 302 4 := by decide +kernel

theorem erdos1011PriceS10A4L5Range302Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range302Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range302 {R J : Nat}
    (hR : 302 ≤ R ∧ R < 306) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range302Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range302Keys erdos1011PriceS10A4L5Range302Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range302
