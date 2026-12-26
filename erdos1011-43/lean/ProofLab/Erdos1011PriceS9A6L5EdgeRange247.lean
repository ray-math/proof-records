import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange247Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange247Table : List Erdos1011PriceWitness := [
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
  ⟨247, 97, 3, 8, 77⟩,
  ⟨247, 98, 3, 8, 77⟩,
  ⟨247, 100, 4, 6, 76⟩,
  ⟨247, 101, 3, 8, 87⟩,
  ⟨247, 112, 4, 6, 76⟩,
  ⟨247, 114, 3, 8, 87⟩,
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
  ⟨247, 161, 3, 8, 77⟩,
  ⟨247, 162, 3, 8, 77⟩,
  ⟨247, 164, 4, 6, 76⟩,
  ⟨247, 165, 3, 8, 87⟩,
  ⟨247, 176, 4, 6, 76⟩,
  ⟨247, 178, 3, 8, 87⟩,
  ⟨247, 180, 4, 8, 88⟩,
  ⟨247, 192, 4, 6, 60⟩,
  ⟨247, 193, 3, 8, 77⟩,
  ⟨247, 194, 3, 8, 77⟩,
  ⟨247, 196, 4, 6, 76⟩,
  ⟨247, 197, 3, 8, 87⟩,
  ⟨247, 208, 4, 6, 76⟩,
  ⟨247, 210, 3, 8, 87⟩,
  ⟨247, 212, 4, 8, 88⟩,
  ⟨247, 224, 3, 8, 76⟩,
  ⟨247, 225, 2, 10, 82⟩,
  ⟨247, 226, 2, 10, 82⟩,
  ⟨247, 228, 2, 10, 84⟩,
  ⟨247, 229, 2, 10, 86⟩,
  ⟨247, 240, 2, 10, 84⟩,
  ⟨247, 242, 2, 10, 86⟩,
  ⟨247, 244, 2, 10, 88⟩]

theorem erdos1011PriceS9A6L5EdgeRange247Keys : erdos1011PriceS9A6L5EdgeRange247Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange247Domain 247 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange247Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange247Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange247 {R J : Nat}
    (hR : 247 ≤ R ∧ R < 248) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange247Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange247Keys erdos1011PriceS9A6L5EdgeRange247Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange247
