import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange251Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange251Table : List Erdos1011PriceWitness := [
  ⟨251, 1, 6, 6, 52⟩,
  ⟨251, 2, 6, 4, 52⟩,
  ⟨251, 8, 6, 4, 52⟩,
  ⟨251, 9, 6, 6, 84⟩,
  ⟨251, 10, 6, 6, 84⟩,
  ⟨251, 16, 6, 6, 52⟩,
  ⟨251, 18, 6, 6, 84⟩,
  ⟨251, 32, 6, 6, 52⟩,
  ⟨251, 33, 6, 8, 84⟩,
  ⟨251, 34, 6, 6, 84⟩,
  ⟨251, 40, 6, 6, 84⟩,
  ⟨251, 41, 6, 8, 106⟩,
  ⟨251, 42, 6, 8, 106⟩,
  ⟨251, 48, 6, 8, 84⟩,
  ⟨251, 50, 6, 8, 106⟩,
  ⟨251, 64, 6, 6, 52⟩,
  ⟨251, 65, 6, 8, 84⟩,
  ⟨251, 66, 6, 6, 84⟩,
  ⟨251, 72, 6, 6, 84⟩,
  ⟨251, 73, 6, 8, 106⟩,
  ⟨251, 74, 6, 8, 106⟩,
  ⟨251, 80, 6, 8, 84⟩,
  ⟨251, 82, 6, 8, 106⟩,
  ⟨251, 96, 6, 8, 84⟩,
  ⟨251, 97, 4, 10, 106⟩,
  ⟨251, 98, 6, 8, 106⟩,
  ⟨251, 104, 6, 8, 106⟩,
  ⟨251, 105, 4, 10, 116⟩,
  ⟨251, 106, 5, 10, 120⟩,
  ⟨251, 112, 4, 10, 106⟩,
  ⟨251, 114, 4, 10, 116⟩,
  ⟨251, 128, 6, 6, 52⟩,
  ⟨251, 129, 6, 8, 84⟩,
  ⟨251, 130, 6, 6, 84⟩,
  ⟨251, 136, 6, 6, 84⟩,
  ⟨251, 137, 6, 8, 106⟩,
  ⟨251, 138, 6, 8, 106⟩,
  ⟨251, 144, 6, 8, 84⟩,
  ⟨251, 146, 6, 8, 106⟩,
  ⟨251, 160, 6, 8, 84⟩,
  ⟨251, 161, 4, 10, 106⟩,
  ⟨251, 162, 6, 8, 106⟩,
  ⟨251, 168, 6, 8, 106⟩,
  ⟨251, 169, 4, 10, 116⟩,
  ⟨251, 170, 5, 10, 120⟩,
  ⟨251, 176, 4, 10, 106⟩,
  ⟨251, 178, 4, 10, 116⟩,
  ⟨251, 192, 6, 8, 84⟩,
  ⟨251, 193, 4, 10, 106⟩,
  ⟨251, 194, 6, 8, 106⟩,
  ⟨251, 200, 6, 8, 106⟩,
  ⟨251, 201, 4, 10, 116⟩,
  ⟨251, 202, 5, 10, 120⟩,
  ⟨251, 208, 4, 10, 106⟩,
  ⟨251, 210, 4, 10, 116⟩,
  ⟨251, 224, 4, 10, 104⟩,
  ⟨251, 225, 4, 12, 112⟩,
  ⟨251, 226, 4, 10, 114⟩,
  ⟨251, 232, 4, 10, 114⟩,
  ⟨251, 233, 4, 12, 116⟩,
  ⟨251, 234, 4, 12, 122⟩,
  ⟨251, 240, 4, 12, 112⟩,
  ⟨251, 242, 4, 12, 116⟩]

theorem erdos1011PriceS10A7L5EdgeRange251Keys : erdos1011PriceS10A7L5EdgeRange251Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange251Domain 251 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange251Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange251Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange251 {R J : Nat}
    (hR : 251 ≤ R ∧ R < 252) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange251Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange251Keys erdos1011PriceS10A7L5EdgeRange251Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange251
