import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range247Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range247Table : List Erdos1011PriceWitness := [
  ⟨247, 1, 4, 4, 38⟩,
  ⟨247, 2, 4, 4, 38⟩,
  ⟨247, 4, 4, 2, 38⟩,
  ⟨247, 5, 4, 4, 60⟩,
  ⟨247, 16, 4, 2, 38⟩,
  ⟨247, 18, 4, 4, 60⟩,
  ⟨247, 20, 4, 4, 60⟩,
  ⟨247, 32, 4, 4, 38⟩,
  ⟨247, 33, 4, 6, 60⟩,
  ⟨247, 34, 4, 6, 60⟩,
  ⟨247, 36, 4, 4, 60⟩,
  ⟨247, 37, 4, 6, 76⟩,
  ⟨247, 48, 4, 4, 60⟩,
  ⟨247, 50, 4, 6, 76⟩,
  ⟨247, 52, 4, 6, 76⟩,
  ⟨247, 64, 4, 4, 38⟩,
  ⟨247, 65, 4, 6, 60⟩,
  ⟨247, 66, 4, 6, 60⟩,
  ⟨247, 68, 4, 4, 60⟩,
  ⟨247, 69, 4, 6, 76⟩,
  ⟨247, 80, 4, 4, 60⟩,
  ⟨247, 82, 4, 6, 76⟩,
  ⟨247, 84, 4, 6, 76⟩,
  ⟨247, 96, 4, 6, 60⟩,
  ⟨247, 97, 3, 8, 76⟩,
  ⟨247, 98, 3, 8, 76⟩,
  ⟨247, 100, 4, 6, 76⟩,
  ⟨247, 101, 3, 8, 85⟩,
  ⟨247, 112, 4, 6, 76⟩,
  ⟨247, 114, 3, 8, 85⟩,
  ⟨247, 116, 4, 8, 88⟩,
  ⟨247, 128, 4, 4, 38⟩,
  ⟨247, 129, 4, 6, 60⟩,
  ⟨247, 130, 4, 6, 60⟩,
  ⟨247, 132, 4, 4, 60⟩,
  ⟨247, 133, 4, 6, 76⟩,
  ⟨247, 144, 4, 4, 60⟩,
  ⟨247, 146, 4, 6, 76⟩,
  ⟨247, 148, 4, 6, 76⟩,
  ⟨247, 160, 4, 6, 60⟩,
  ⟨247, 161, 3, 8, 76⟩,
  ⟨247, 162, 3, 8, 76⟩,
  ⟨247, 164, 4, 6, 76⟩,
  ⟨247, 165, 3, 8, 85⟩,
  ⟨247, 176, 4, 6, 76⟩,
  ⟨247, 178, 3, 8, 85⟩,
  ⟨247, 180, 4, 8, 88⟩,
  ⟨247, 192, 4, 6, 60⟩,
  ⟨247, 193, 3, 8, 76⟩,
  ⟨247, 194, 3, 8, 76⟩,
  ⟨247, 196, 4, 6, 76⟩,
  ⟨247, 197, 3, 8, 85⟩,
  ⟨247, 208, 4, 6, 76⟩,
  ⟨247, 210, 3, 8, 85⟩,
  ⟨247, 212, 4, 8, 88⟩,
  ⟨247, 224, 3, 8, 74⟩,
  ⟨247, 225, 2, 10, 80⟩,
  ⟨247, 226, 2, 10, 80⟩,
  ⟨247, 228, 2, 8, 80⟩,
  ⟨247, 229, 0, 10, 82⟩,
  ⟨247, 240, 2, 8, 80⟩,
  ⟨247, 242, 0, 10, 82⟩,
  ⟨247, 244, 0, 10, 82⟩]

theorem erdos1011PriceS9A5L5Range247Keys : erdos1011PriceS9A5L5Range247Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range247Domain 247 1 := by decide +kernel

theorem erdos1011PriceS9A5L5Range247Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range247Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range247 {R J : Nat}
    (hR : 247 ≤ R ∧ R < 248) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range247Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range247Keys erdos1011PriceS9A5L5Range247Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range247
