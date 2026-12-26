import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range189Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range189Table : List Erdos1011PriceWitness := [
  ⟨189, 1, 6, 4, 44⟩,
  ⟨189, 4, 6, 4, 44⟩,
  ⟨189, 5, 6, 6, 70⟩,
  ⟨189, 8, 6, 6, 44⟩,
  ⟨189, 9, 6, 6, 70⟩,
  ⟨189, 16, 6, 6, 44⟩,
  ⟨189, 20, 6, 6, 70⟩,
  ⟨189, 32, 6, 6, 44⟩,
  ⟨189, 33, 6, 6, 70⟩,
  ⟨189, 36, 6, 6, 70⟩,
  ⟨189, 37, 6, 8, 84⟩,
  ⟨189, 40, 6, 8, 68⟩,
  ⟨189, 41, 4, 8, 82⟩,
  ⟨189, 48, 6, 8, 68⟩,
  ⟨189, 52, 4, 8, 82⟩,
  ⟨189, 128, 6, 6, 44⟩,
  ⟨189, 129, 6, 6, 70⟩,
  ⟨189, 132, 6, 6, 70⟩,
  ⟨189, 133, 6, 8, 84⟩,
  ⟨189, 136, 6, 8, 68⟩,
  ⟨189, 137, 4, 8, 82⟩,
  ⟨189, 144, 6, 8, 68⟩,
  ⟨189, 148, 4, 8, 82⟩,
  ⟨189, 160, 6, 8, 68⟩,
  ⟨189, 161, 4, 8, 82⟩,
  ⟨189, 164, 4, 8, 82⟩,
  ⟨189, 165, 4, 8, 84⟩,
  ⟨189, 168, 4, 8, 74⟩,
  ⟨189, 169, 4, 8, 76⟩,
  ⟨189, 176, 4, 8, 74⟩,
  ⟨189, 180, 4, 8, 76⟩,
  ⟨190, 2, 6, 4, 44⟩,
  ⟨190, 4, 6, 6, 44⟩,
  ⟨190, 8, 6, 6, 44⟩,
  ⟨190, 10, 6, 6, 70⟩,
  ⟨190, 16, 6, 4, 44⟩,
  ⟨190, 18, 6, 6, 70⟩,
  ⟨190, 20, 6, 6, 70⟩,
  ⟨190, 32, 6, 6, 44⟩,
  ⟨190, 34, 6, 6, 70⟩,
  ⟨190, 36, 6, 8, 68⟩,
  ⟨190, 40, 6, 8, 68⟩,
  ⟨190, 42, 4, 8, 82⟩,
  ⟨190, 48, 6, 6, 70⟩,
  ⟨190, 50, 6, 8, 84⟩,
  ⟨190, 52, 4, 8, 82⟩,
  ⟨190, 128, 6, 6, 44⟩,
  ⟨190, 130, 6, 6, 70⟩,
  ⟨190, 132, 6, 8, 68⟩,
  ⟨190, 136, 6, 8, 68⟩,
  ⟨190, 138, 4, 8, 82⟩,
  ⟨190, 144, 6, 6, 70⟩,
  ⟨190, 146, 6, 8, 84⟩,
  ⟨190, 148, 4, 8, 82⟩,
  ⟨190, 160, 6, 8, 68⟩,
  ⟨190, 162, 4, 8, 82⟩,
  ⟨190, 164, 4, 8, 74⟩,
  ⟨190, 168, 4, 8, 74⟩,
  ⟨190, 170, 4, 8, 76⟩,
  ⟨190, 176, 4, 8, 82⟩,
  ⟨190, 178, 4, 8, 84⟩,
  ⟨190, 180, 4, 8, 76⟩]

theorem erdos1011PriceS9A4L5Range189Keys : erdos1011PriceS9A4L5Range189Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range189Domain 189 2 := by decide +kernel

theorem erdos1011PriceS9A4L5Range189Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range189Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range189 {R J : Nat}
    (hR : 189 ≤ R ∧ R < 191) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range189Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range189Keys erdos1011PriceS9A4L5Range189Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range189
