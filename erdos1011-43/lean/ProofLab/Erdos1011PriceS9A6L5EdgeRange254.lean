import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange254Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange254Table : List Erdos1011PriceWitness := [
  ⟨254, 2, 4, 2, 38⟩,
  ⟨254, 4, 4, 4, 38⟩,
  ⟨254, 8, 4, 4, 38⟩,
  ⟨254, 10, 4, 4, 60⟩,
  ⟨254, 16, 4, 2, 38⟩,
  ⟨254, 18, 4, 4, 60⟩,
  ⟨254, 20, 4, 4, 60⟩,
  ⟨254, 32, 4, 4, 38⟩,
  ⟨254, 34, 4, 4, 60⟩,
  ⟨254, 36, 4, 6, 60⟩,
  ⟨254, 40, 4, 6, 60⟩,
  ⟨254, 42, 4, 6, 76⟩,
  ⟨254, 48, 4, 4, 60⟩,
  ⟨254, 50, 4, 6, 76⟩,
  ⟨254, 52, 4, 6, 76⟩,
  ⟨254, 64, 4, 4, 38⟩,
  ⟨254, 66, 4, 4, 60⟩,
  ⟨254, 68, 4, 6, 60⟩,
  ⟨254, 72, 4, 6, 60⟩,
  ⟨254, 74, 4, 6, 76⟩,
  ⟨254, 80, 4, 4, 60⟩,
  ⟨254, 82, 4, 6, 76⟩,
  ⟨254, 84, 4, 6, 76⟩,
  ⟨254, 96, 4, 6, 60⟩,
  ⟨254, 98, 4, 6, 76⟩,
  ⟨254, 100, 3, 8, 77⟩,
  ⟨254, 104, 3, 8, 77⟩,
  ⟨254, 106, 3, 8, 87⟩,
  ⟨254, 112, 4, 6, 76⟩,
  ⟨254, 114, 4, 8, 88⟩,
  ⟨254, 116, 3, 8, 87⟩,
  ⟨254, 128, 4, 4, 38⟩,
  ⟨254, 130, 4, 4, 60⟩,
  ⟨254, 132, 4, 6, 60⟩,
  ⟨254, 136, 4, 6, 60⟩,
  ⟨254, 138, 4, 6, 76⟩,
  ⟨254, 144, 4, 4, 60⟩,
  ⟨254, 146, 4, 6, 76⟩,
  ⟨254, 148, 4, 6, 76⟩,
  ⟨254, 160, 4, 6, 60⟩,
  ⟨254, 162, 4, 6, 76⟩,
  ⟨254, 164, 3, 8, 77⟩,
  ⟨254, 168, 3, 8, 77⟩,
  ⟨254, 170, 3, 8, 87⟩,
  ⟨254, 176, 4, 6, 76⟩,
  ⟨254, 178, 4, 8, 88⟩,
  ⟨254, 180, 3, 8, 87⟩,
  ⟨254, 192, 4, 6, 60⟩,
  ⟨254, 194, 4, 6, 76⟩,
  ⟨254, 196, 3, 8, 77⟩,
  ⟨254, 200, 3, 8, 77⟩,
  ⟨254, 202, 3, 8, 87⟩,
  ⟨254, 208, 4, 6, 76⟩,
  ⟨254, 210, 4, 8, 88⟩,
  ⟨254, 212, 3, 8, 87⟩,
  ⟨254, 224, 3, 8, 76⟩,
  ⟨254, 226, 2, 10, 84⟩,
  ⟨254, 228, 2, 10, 82⟩,
  ⟨254, 232, 2, 10, 82⟩,
  ⟨254, 234, 2, 10, 86⟩,
  ⟨254, 240, 2, 10, 84⟩,
  ⟨254, 242, 2, 10, 88⟩,
  ⟨254, 244, 2, 10, 86⟩]

theorem erdos1011PriceS9A6L5EdgeRange254Keys : erdos1011PriceS9A6L5EdgeRange254Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange254Domain 254 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange254Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange254Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange254 {R J : Nat}
    (hR : 254 ≤ R ∧ R < 255) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange254Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange254Keys erdos1011PriceS9A6L5EdgeRange254Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange254
