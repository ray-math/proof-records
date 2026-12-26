import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange251Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange251Table : List Erdos1011PriceWitness := [
  ⟨251, 1, 4, 4, 38⟩,
  ⟨251, 2, 4, 2, 38⟩,
  ⟨251, 8, 4, 2, 38⟩,
  ⟨251, 9, 4, 4, 60⟩,
  ⟨251, 10, 4, 4, 60⟩,
  ⟨251, 16, 4, 4, 38⟩,
  ⟨251, 18, 4, 4, 60⟩,
  ⟨251, 32, 4, 4, 38⟩,
  ⟨251, 33, 4, 6, 60⟩,
  ⟨251, 34, 4, 4, 60⟩,
  ⟨251, 40, 4, 4, 60⟩,
  ⟨251, 41, 4, 6, 76⟩,
  ⟨251, 42, 4, 6, 76⟩,
  ⟨251, 48, 4, 6, 60⟩,
  ⟨251, 50, 4, 6, 76⟩,
  ⟨251, 64, 4, 4, 38⟩,
  ⟨251, 65, 4, 6, 60⟩,
  ⟨251, 66, 4, 4, 60⟩,
  ⟨251, 72, 4, 4, 60⟩,
  ⟨251, 73, 4, 6, 76⟩,
  ⟨251, 74, 4, 6, 76⟩,
  ⟨251, 80, 4, 6, 60⟩,
  ⟨251, 82, 4, 6, 76⟩,
  ⟨251, 96, 4, 6, 60⟩,
  ⟨251, 97, 3, 8, 77⟩,
  ⟨251, 98, 4, 6, 76⟩,
  ⟨251, 104, 4, 6, 76⟩,
  ⟨251, 105, 3, 8, 87⟩,
  ⟨251, 106, 4, 8, 88⟩,
  ⟨251, 112, 3, 8, 77⟩,
  ⟨251, 114, 3, 8, 87⟩,
  ⟨251, 128, 4, 4, 38⟩,
  ⟨251, 129, 4, 6, 60⟩,
  ⟨251, 130, 4, 4, 60⟩,
  ⟨251, 136, 4, 4, 60⟩,
  ⟨251, 137, 4, 6, 76⟩,
  ⟨251, 138, 4, 6, 76⟩,
  ⟨251, 144, 4, 6, 60⟩,
  ⟨251, 146, 4, 6, 76⟩,
  ⟨251, 160, 4, 6, 60⟩,
  ⟨251, 161, 3, 8, 77⟩,
  ⟨251, 162, 4, 6, 76⟩,
  ⟨251, 168, 4, 6, 76⟩,
  ⟨251, 169, 3, 8, 87⟩,
  ⟨251, 170, 4, 8, 88⟩,
  ⟨251, 176, 3, 8, 77⟩,
  ⟨251, 178, 3, 8, 87⟩,
  ⟨251, 192, 4, 6, 60⟩,
  ⟨251, 193, 3, 8, 77⟩,
  ⟨251, 194, 4, 6, 76⟩,
  ⟨251, 200, 4, 6, 76⟩,
  ⟨251, 201, 3, 8, 87⟩,
  ⟨251, 202, 4, 8, 88⟩,
  ⟨251, 208, 3, 8, 77⟩,
  ⟨251, 210, 3, 8, 87⟩,
  ⟨251, 224, 3, 8, 76⟩,
  ⟨251, 225, 2, 10, 82⟩,
  ⟨251, 226, 2, 10, 84⟩,
  ⟨251, 232, 2, 10, 84⟩,
  ⟨251, 233, 2, 10, 86⟩,
  ⟨251, 234, 2, 10, 88⟩,
  ⟨251, 240, 2, 10, 82⟩,
  ⟨251, 242, 2, 10, 86⟩]

theorem erdos1011PriceS9A6L5EdgeRange251Keys : erdos1011PriceS9A6L5EdgeRange251Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange251Domain 251 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange251Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange251Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange251 {R J : Nat}
    (hR : 251 ≤ R ∧ R < 252) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange251Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange251Keys erdos1011PriceS9A6L5EdgeRange251Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange251
