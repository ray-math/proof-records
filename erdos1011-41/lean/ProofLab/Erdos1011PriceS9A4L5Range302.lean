import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range302Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range302Table : List Erdos1011PriceWitness := [
  ⟨302, 2, 8, 6, 40⟩,
  ⟨302, 4, 8, 8, 40⟩,
  ⟨302, 8, 8, 6, 40⟩,
  ⟨302, 10, 6, 8, 64⟩,
  ⟨302, 32, 8, 8, 40⟩,
  ⟨302, 34, 6, 8, 62⟩,
  ⟨302, 36, 6, 8, 60⟩,
  ⟨302, 40, 6, 8, 62⟩,
  ⟨302, 42, 6, 8, 68⟩,
  ⟨302, 256, 8, 8, 40⟩,
  ⟨302, 258, 6, 8, 62⟩,
  ⟨302, 260, 6, 8, 60⟩,
  ⟨302, 264, 6, 8, 62⟩,
  ⟨302, 266, 6, 8, 68⟩,
  ⟨302, 288, 6, 8, 60⟩,
  ⟨302, 290, 6, 8, 66⟩,
  ⟨302, 292, 6, 8, 64⟩,
  ⟨302, 296, 6, 8, 66⟩,
  ⟨302, 298, 6, 8, 60⟩,
  ⟨303, 1, 6, 4, 44⟩,
  ⟨303, 2, 6, 6, 44⟩,
  ⟨303, 4, 6, 6, 44⟩,
  ⟨303, 5, 6, 6, 70⟩,
  ⟨303, 8, 6, 4, 44⟩,
  ⟨303, 9, 6, 6, 70⟩,
  ⟨303, 10, 6, 6, 70⟩,
  ⟨303, 32, 6, 6, 44⟩,
  ⟨303, 33, 6, 6, 70⟩,
  ⟨303, 34, 6, 8, 68⟩,
  ⟨303, 36, 6, 8, 68⟩,
  ⟨303, 37, 4, 8, 82⟩,
  ⟨303, 40, 6, 6, 70⟩,
  ⟨303, 41, 6, 8, 84⟩,
  ⟨303, 42, 4, 8, 82⟩,
  ⟨303, 256, 6, 6, 44⟩,
  ⟨303, 257, 6, 6, 70⟩,
  ⟨303, 258, 6, 8, 68⟩,
  ⟨303, 260, 6, 8, 68⟩,
  ⟨303, 261, 4, 8, 82⟩,
  ⟨303, 264, 6, 6, 70⟩,
  ⟨303, 265, 6, 8, 84⟩,
  ⟨303, 266, 4, 8, 82⟩,
  ⟨303, 288, 6, 8, 68⟩,
  ⟨303, 289, 4, 8, 82⟩,
  ⟨303, 290, 4, 8, 74⟩,
  ⟨303, 292, 4, 8, 74⟩,
  ⟨303, 293, 4, 8, 76⟩,
  ⟨303, 296, 4, 8, 82⟩,
  ⟨303, 297, 4, 8, 84⟩,
  ⟨303, 298, 4, 8, 76⟩,
  ⟨304, 16, 8, 8, 24⟩,
  ⟨304, 32, 8, 8, 24⟩,
  ⟨304, 48, 8, 8, 32⟩,
  ⟨304, 256, 8, 8, 24⟩,
  ⟨304, 272, 8, 8, 32⟩,
  ⟨304, 288, 6, 8, 32⟩,
  ⟨304, 304, 0, 8, 24⟩,
  ⟨305, 1, 8, 8, 32⟩,
  ⟨305, 16, 8, 8, 32⟩,
  ⟨305, 32, 8, 8, 32⟩,
  ⟨305, 33, 8, 8, 48⟩,
  ⟨305, 48, 8, 8, 48⟩,
  ⟨305, 256, 8, 8, 32⟩,
  ⟨305, 257, 8, 8, 48⟩,
  ⟨305, 272, 8, 8, 48⟩,
  ⟨305, 288, 6, 8, 48⟩,
  ⟨305, 289, 6, 8, 46⟩,
  ⟨305, 304, 6, 8, 46⟩]

theorem erdos1011PriceS9A4L5Range302Keys : erdos1011PriceS9A4L5Range302Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range302Domain 302 4 := by decide +kernel

theorem erdos1011PriceS9A4L5Range302Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range302Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range302 {R J : Nat}
    (hR : 302 ≤ R ∧ R < 306) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range302Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range302Keys erdos1011PriceS9A4L5Range302Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range302
