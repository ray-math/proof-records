import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange253Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange253Table : List Erdos1011PriceWitness := [
  ⟨253, 1, 6, 4, 52⟩,
  ⟨253, 4, 6, 4, 52⟩,
  ⟨253, 5, 6, 6, 84⟩,
  ⟨253, 8, 6, 6, 52⟩,
  ⟨253, 9, 6, 6, 84⟩,
  ⟨253, 16, 6, 6, 52⟩,
  ⟨253, 17, 6, 6, 84⟩,
  ⟨253, 20, 6, 6, 84⟩,
  ⟨253, 21, 6, 8, 106⟩,
  ⟨253, 32, 6, 6, 52⟩,
  ⟨253, 33, 6, 6, 84⟩,
  ⟨253, 36, 6, 6, 84⟩,
  ⟨253, 37, 6, 8, 106⟩,
  ⟨253, 40, 6, 8, 84⟩,
  ⟨253, 41, 6, 8, 106⟩,
  ⟨253, 64, 6, 6, 52⟩,
  ⟨253, 68, 6, 6, 84⟩,
  ⟨253, 72, 6, 8, 84⟩,
  ⟨253, 80, 6, 8, 84⟩,
  ⟨253, 84, 6, 8, 106⟩,
  ⟨253, 128, 6, 6, 52⟩,
  ⟨253, 129, 6, 6, 84⟩,
  ⟨253, 132, 6, 6, 84⟩,
  ⟨253, 133, 6, 8, 106⟩,
  ⟨253, 136, 6, 8, 84⟩,
  ⟨253, 137, 6, 8, 106⟩,
  ⟨253, 144, 6, 8, 84⟩,
  ⟨253, 145, 6, 8, 106⟩,
  ⟨253, 148, 6, 8, 106⟩,
  ⟨253, 149, 5, 10, 120⟩,
  ⟨253, 160, 6, 8, 84⟩,
  ⟨253, 161, 6, 8, 106⟩,
  ⟨253, 164, 6, 8, 106⟩,
  ⟨253, 165, 5, 10, 120⟩,
  ⟨253, 168, 4, 10, 106⟩,
  ⟨253, 169, 4, 10, 116⟩,
  ⟨253, 192, 6, 8, 84⟩,
  ⟨253, 196, 6, 8, 106⟩,
  ⟨253, 200, 4, 10, 104⟩,
  ⟨253, 208, 4, 10, 106⟩,
  ⟨253, 212, 4, 10, 116⟩]

theorem erdos1011PriceS10A6L7EdgeRange253Keys : erdos1011PriceS10A6L7EdgeRange253Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange253Domain 253 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange253Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange253Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange253 {R J : Nat}
    (hR : 253 ≤ R ∧ R < 254) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange253Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange253Keys erdos1011PriceS10A6L7EdgeRange253Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange253
