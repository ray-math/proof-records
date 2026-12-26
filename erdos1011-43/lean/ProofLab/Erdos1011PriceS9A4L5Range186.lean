import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range186Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range186Table : List Erdos1011PriceWitness := [
  ⟨186, 2, 8, 4, 38⟩,
  ⟨186, 8, 8, 6, 40⟩,
  ⟨186, 10, 8, 6, 64⟩,
  ⟨186, 16, 8, 6, 40⟩,
  ⟨186, 18, 8, 6, 64⟩,
  ⟨186, 32, 8, 8, 40⟩,
  ⟨186, 34, 6, 8, 64⟩,
  ⟨186, 40, 6, 8, 62⟩,
  ⟨186, 42, 6, 8, 70⟩,
  ⟨186, 48, 6, 8, 62⟩,
  ⟨186, 50, 6, 8, 70⟩,
  ⟨186, 128, 8, 8, 40⟩,
  ⟨186, 130, 6, 8, 64⟩,
  ⟨186, 136, 6, 8, 62⟩,
  ⟨186, 138, 6, 8, 70⟩,
  ⟨186, 144, 6, 8, 62⟩,
  ⟨186, 146, 6, 8, 70⟩,
  ⟨186, 160, 6, 8, 56⟩,
  ⟨186, 162, 6, 8, 64⟩,
  ⟨186, 168, 4, 8, 60⟩,
  ⟨186, 170, 4, 8, 58⟩,
  ⟨186, 176, 4, 8, 60⟩,
  ⟨186, 178, 4, 8, 58⟩,
  ⟨187, 1, 6, 6, 44⟩,
  ⟨187, 2, 6, 4, 44⟩,
  ⟨187, 8, 6, 4, 44⟩,
  ⟨187, 9, 6, 6, 70⟩,
  ⟨187, 10, 6, 6, 70⟩,
  ⟨187, 16, 6, 6, 44⟩,
  ⟨187, 18, 6, 6, 70⟩,
  ⟨187, 32, 6, 6, 44⟩,
  ⟨187, 33, 6, 8, 68⟩,
  ⟨187, 34, 6, 6, 70⟩,
  ⟨187, 40, 6, 6, 70⟩,
  ⟨187, 41, 4, 8, 82⟩,
  ⟨187, 42, 6, 8, 84⟩,
  ⟨187, 48, 6, 8, 68⟩,
  ⟨187, 50, 4, 8, 82⟩,
  ⟨187, 128, 6, 6, 44⟩,
  ⟨187, 129, 6, 8, 68⟩,
  ⟨187, 130, 6, 6, 70⟩,
  ⟨187, 136, 6, 6, 70⟩,
  ⟨187, 137, 4, 8, 82⟩,
  ⟨187, 138, 6, 8, 84⟩,
  ⟨187, 144, 6, 8, 68⟩,
  ⟨187, 146, 4, 8, 82⟩,
  ⟨187, 160, 6, 8, 68⟩,
  ⟨187, 161, 4, 8, 74⟩,
  ⟨187, 162, 4, 8, 82⟩,
  ⟨187, 168, 4, 8, 82⟩,
  ⟨187, 169, 4, 8, 76⟩,
  ⟨187, 170, 4, 8, 84⟩,
  ⟨187, 176, 4, 8, 74⟩,
  ⟨187, 178, 4, 8, 76⟩,
  ⟨188, 4, 8, 6, 40⟩,
  ⟨188, 8, 8, 8, 40⟩,
  ⟨188, 16, 8, 6, 40⟩,
  ⟨188, 20, 6, 8, 64⟩,
  ⟨188, 32, 8, 8, 40⟩,
  ⟨188, 36, 6, 8, 62⟩,
  ⟨188, 40, 6, 8, 60⟩,
  ⟨188, 48, 6, 8, 62⟩,
  ⟨188, 52, 6, 8, 68⟩,
  ⟨188, 128, 8, 8, 40⟩,
  ⟨188, 132, 6, 8, 62⟩,
  ⟨188, 136, 6, 8, 60⟩,
  ⟨188, 144, 6, 8, 62⟩,
  ⟨188, 148, 6, 8, 68⟩,
  ⟨188, 160, 6, 8, 60⟩,
  ⟨188, 164, 6, 8, 66⟩,
  ⟨188, 168, 6, 8, 64⟩,
  ⟨188, 176, 6, 8, 66⟩,
  ⟨188, 180, 6, 8, 60⟩]

theorem erdos1011PriceS9A4L5Range186Keys : erdos1011PriceS9A4L5Range186Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range186Domain 186 3 := by decide +kernel

theorem erdos1011PriceS9A4L5Range186Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range186Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range186 {R J : Nat}
    (hR : 186 ≤ R ∧ R < 189) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range186Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range186Keys erdos1011PriceS9A4L5Range186Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range186
