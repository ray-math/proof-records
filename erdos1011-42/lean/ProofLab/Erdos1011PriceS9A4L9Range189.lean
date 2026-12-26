import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range189Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range189Table : List Erdos1011PriceWitness := [
  ⟨189, 1, 6, 2, 38⟩,
  ⟨189, 4, 6, 4, 40⟩,
  ⟨189, 5, 6, 4, 64⟩,
  ⟨189, 8, 6, 6, 40⟩,
  ⟨189, 9, 4, 6, 60⟩,
  ⟨189, 16, 6, 6, 40⟩,
  ⟨189, 17, 4, 6, 60⟩,
  ⟨189, 20, 4, 6, 60⟩,
  ⟨189, 21, 4, 6, 72⟩,
  ⟨189, 32, 6, 4, 40⟩,
  ⟨189, 33, 6, 4, 62⟩,
  ⟨189, 36, 4, 6, 64⟩,
  ⟨189, 37, 4, 6, 74⟩,
  ⟨189, 40, 4, 6, 60⟩,
  ⟨189, 41, 4, 6, 70⟩,
  ⟨189, 128, 6, 2, 38⟩,
  ⟨189, 129, 6, 4, 60⟩,
  ⟨189, 132, 6, 4, 62⟩,
  ⟨189, 133, 4, 4, 76⟩,
  ⟨189, 136, 4, 6, 60⟩,
  ⟨189, 137, 4, 6, 70⟩,
  ⟨189, 144, 4, 6, 60⟩,
  ⟨189, 145, 4, 6, 70⟩,
  ⟨189, 148, 4, 6, 70⟩,
  ⟨189, 149, 4, 6, 76⟩,
  ⟨189, 160, 6, 4, 64⟩,
  ⟨189, 161, 4, 4, 76⟩,
  ⟨189, 164, 4, 6, 74⟩,
  ⟨189, 165, 4, 6, 78⟩,
  ⟨189, 168, 4, 6, 72⟩,
  ⟨189, 169, 4, 6, 76⟩,
  ⟨190, 2, 6, 4, 36⟩,
  ⟨190, 4, 4, 6, 36⟩,
  ⟨190, 8, 4, 6, 36⟩,
  ⟨190, 10, 4, 6, 54⟩,
  ⟨190, 16, 4, 6, 36⟩,
  ⟨190, 18, 4, 6, 54⟩,
  ⟨190, 20, 4, 6, 54⟩,
  ⟨190, 32, 6, 4, 34⟩,
  ⟨190, 34, 4, 4, 56⟩,
  ⟨190, 36, 4, 6, 54⟩,
  ⟨190, 40, 4, 6, 54⟩,
  ⟨190, 42, 4, 6, 66⟩,
  ⟨190, 128, 6, 2, 34⟩,
  ⟨190, 130, 4, 4, 54⟩,
  ⟨190, 132, 4, 6, 54⟩,
  ⟨190, 136, 4, 6, 54⟩,
  ⟨190, 138, 4, 6, 64⟩,
  ⟨190, 144, 4, 6, 54⟩,
  ⟨190, 146, 4, 6, 64⟩,
  ⟨190, 148, 4, 6, 66⟩,
  ⟨190, 160, 4, 4, 56⟩,
  ⟨190, 162, 4, 6, 66⟩,
  ⟨190, 164, 4, 6, 66⟩,
  ⟨190, 168, 4, 6, 66⟩,
  ⟨190, 170, 4, 6, 72⟩]

theorem erdos1011PriceS9A4L9Range189Keys : erdos1011PriceS9A4L9Range189Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range189Domain 189 2 := by decide +kernel

theorem erdos1011PriceS9A4L9Range189Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range189Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range189 {R J : Nat}
    (hR : 189 ≤ R ∧ R < 191) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range189Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range189Keys erdos1011PriceS9A4L9Range189Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range189
