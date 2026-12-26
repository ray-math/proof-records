import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range302Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range302Table : List Erdos1011PriceWitness := [
  ⟨302, 2, 6, 6, 34⟩,
  ⟨302, 4, 6, 8, 32⟩,
  ⟨302, 8, 6, 6, 34⟩,
  ⟨302, 10, 6, 6, 52⟩,
  ⟨302, 32, 6, 4, 34⟩,
  ⟨302, 34, 6, 6, 52⟩,
  ⟨302, 36, 4, 8, 50⟩,
  ⟨302, 40, 6, 6, 54⟩,
  ⟨302, 42, 6, 6, 62⟩,
  ⟨302, 256, 6, 4, 34⟩,
  ⟨302, 258, 6, 6, 54⟩,
  ⟨302, 260, 4, 8, 50⟩,
  ⟨302, 264, 6, 6, 52⟩,
  ⟨302, 266, 6, 6, 62⟩,
  ⟨302, 288, 6, 4, 52⟩,
  ⟨302, 290, 6, 6, 60⟩,
  ⟨302, 292, 4, 8, 56⟩,
  ⟨302, 296, 6, 6, 60⟩,
  ⟨302, 298, 6, 8, 60⟩,
  ⟨303, 1, 4, 6, 36⟩,
  ⟨303, 2, 4, 6, 36⟩,
  ⟨303, 4, 4, 6, 36⟩,
  ⟨303, 5, 4, 6, 54⟩,
  ⟨303, 8, 6, 4, 34⟩,
  ⟨303, 9, 4, 6, 54⟩,
  ⟨303, 10, 4, 6, 54⟩,
  ⟨303, 32, 6, 2, 34⟩,
  ⟨303, 33, 4, 6, 54⟩,
  ⟨303, 34, 4, 6, 54⟩,
  ⟨303, 36, 4, 6, 54⟩,
  ⟨303, 37, 4, 6, 66⟩,
  ⟨303, 40, 4, 4, 56⟩,
  ⟨303, 41, 4, 6, 66⟩,
  ⟨303, 42, 4, 6, 66⟩,
  ⟨303, 256, 6, 4, 36⟩,
  ⟨303, 258, 4, 6, 54⟩,
  ⟨303, 260, 4, 6, 54⟩,
  ⟨303, 264, 4, 4, 56⟩,
  ⟨303, 266, 4, 6, 66⟩,
  ⟨303, 288, 4, 4, 54⟩,
  ⟨303, 290, 4, 6, 64⟩,
  ⟨303, 292, 4, 6, 64⟩,
  ⟨303, 296, 4, 6, 66⟩,
  ⟨303, 298, 4, 6, 72⟩,
  ⟨304, 16, 8, 8, 24⟩,
  ⟨304, 32, 8, 8, 24⟩,
  ⟨304, 256, 8, 6, 24⟩,
  ⟨304, 272, 8, 8, 32⟩,
  ⟨304, 288, 6, 8, 32⟩,
  ⟨305, 1, 6, 6, 28⟩,
  ⟨305, 16, 6, 6, 28⟩,
  ⟨305, 17, 6, 6, 44⟩,
  ⟨305, 32, 6, 6, 28⟩,
  ⟨305, 33, 6, 8, 42⟩,
  ⟨305, 256, 6, 6, 28⟩,
  ⟨305, 272, 6, 8, 42⟩,
  ⟨305, 288, 6, 8, 40⟩,
  ⟨306, 2, 8, 6, 30⟩,
  ⟨306, 16, 6, 8, 30⟩,
  ⟨306, 18, 6, 6, 44⟩,
  ⟨306, 32, 6, 8, 30⟩,
  ⟨306, 34, 6, 8, 44⟩,
  ⟨306, 256, 8, 6, 30⟩,
  ⟨306, 258, 6, 6, 46⟩,
  ⟨306, 272, 6, 8, 44⟩,
  ⟨306, 274, 6, 8, 46⟩,
  ⟨306, 288, 6, 6, 44⟩,
  ⟨306, 290, 6, 8, 46⟩]

theorem erdos1011PriceS9A4L9Range302Keys : erdos1011PriceS9A4L9Range302Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range302Domain 302 5 := by decide +kernel

theorem erdos1011PriceS9A4L9Range302Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range302Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range302 {R J : Nat}
    (hR : 302 ≤ R ∧ R < 307) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range302Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range302Keys erdos1011PriceS9A4L9Range302Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range302
