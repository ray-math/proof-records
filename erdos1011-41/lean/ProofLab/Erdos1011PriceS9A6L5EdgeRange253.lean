import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange253Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange253Table : List Erdos1011PriceWitness := [
  ⟨253, 1, 4, 2, 38⟩,
  ⟨253, 4, 4, 2, 38⟩,
  ⟨253, 5, 4, 4, 60⟩,
  ⟨253, 8, 4, 4, 38⟩,
  ⟨253, 9, 4, 4, 60⟩,
  ⟨253, 16, 4, 4, 38⟩,
  ⟨253, 20, 4, 4, 60⟩,
  ⟨253, 32, 4, 4, 38⟩,
  ⟨253, 33, 4, 4, 60⟩,
  ⟨253, 36, 4, 4, 60⟩,
  ⟨253, 37, 4, 6, 76⟩,
  ⟨253, 40, 4, 6, 60⟩,
  ⟨253, 41, 4, 6, 76⟩,
  ⟨253, 48, 4, 6, 60⟩,
  ⟨253, 52, 4, 6, 76⟩,
  ⟨253, 64, 4, 4, 38⟩,
  ⟨253, 65, 4, 4, 60⟩,
  ⟨253, 68, 4, 4, 60⟩,
  ⟨253, 69, 4, 6, 76⟩,
  ⟨253, 72, 4, 6, 60⟩,
  ⟨253, 73, 4, 6, 76⟩,
  ⟨253, 80, 4, 6, 60⟩,
  ⟨253, 84, 4, 6, 76⟩,
  ⟨253, 96, 4, 6, 60⟩,
  ⟨253, 97, 4, 6, 76⟩,
  ⟨253, 100, 4, 6, 76⟩,
  ⟨253, 101, 4, 8, 88⟩,
  ⟨253, 104, 3, 8, 77⟩,
  ⟨253, 105, 3, 8, 87⟩,
  ⟨253, 112, 3, 8, 77⟩,
  ⟨253, 116, 3, 8, 87⟩,
  ⟨253, 128, 4, 4, 38⟩,
  ⟨253, 129, 4, 4, 60⟩,
  ⟨253, 132, 4, 4, 60⟩,
  ⟨253, 133, 4, 6, 76⟩,
  ⟨253, 136, 4, 6, 60⟩,
  ⟨253, 137, 4, 6, 76⟩,
  ⟨253, 144, 4, 6, 60⟩,
  ⟨253, 148, 4, 6, 76⟩,
  ⟨253, 160, 4, 6, 60⟩,
  ⟨253, 161, 4, 6, 76⟩,
  ⟨253, 164, 4, 6, 76⟩,
  ⟨253, 165, 4, 8, 88⟩,
  ⟨253, 168, 3, 8, 77⟩,
  ⟨253, 169, 3, 8, 87⟩,
  ⟨253, 176, 3, 8, 77⟩,
  ⟨253, 180, 3, 8, 87⟩,
  ⟨253, 192, 4, 6, 60⟩,
  ⟨253, 193, 4, 6, 76⟩,
  ⟨253, 196, 4, 6, 76⟩,
  ⟨253, 197, 4, 8, 88⟩,
  ⟨253, 200, 3, 8, 77⟩,
  ⟨253, 201, 3, 8, 87⟩,
  ⟨253, 208, 3, 8, 77⟩,
  ⟨253, 212, 3, 8, 87⟩,
  ⟨253, 224, 3, 8, 76⟩,
  ⟨253, 225, 2, 10, 84⟩,
  ⟨253, 228, 2, 10, 84⟩,
  ⟨253, 229, 2, 10, 88⟩,
  ⟨253, 232, 2, 10, 82⟩,
  ⟨253, 233, 2, 10, 86⟩,
  ⟨253, 240, 2, 10, 82⟩,
  ⟨253, 244, 2, 10, 86⟩]

theorem erdos1011PriceS9A6L5EdgeRange253Keys : erdos1011PriceS9A6L5EdgeRange253Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange253Domain 253 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange253Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange253Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange253 {R J : Nat}
    (hR : 253 ≤ R ∧ R < 254) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange253Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange253Keys erdos1011PriceS9A6L5EdgeRange253Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange253
