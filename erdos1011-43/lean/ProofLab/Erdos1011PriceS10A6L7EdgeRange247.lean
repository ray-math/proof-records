import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange247Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange247Table : List Erdos1011PriceWitness := [
  ⟨247, 1, 6, 6, 52⟩,
  ⟨247, 2, 6, 6, 52⟩,
  ⟨247, 4, 6, 4, 52⟩,
  ⟨247, 5, 6, 6, 84⟩,
  ⟨247, 16, 6, 4, 52⟩,
  ⟨247, 17, 6, 6, 84⟩,
  ⟨247, 18, 6, 6, 84⟩,
  ⟨247, 20, 6, 6, 84⟩,
  ⟨247, 21, 6, 8, 106⟩,
  ⟨247, 32, 6, 6, 52⟩,
  ⟨247, 33, 6, 8, 84⟩,
  ⟨247, 34, 6, 8, 84⟩,
  ⟨247, 36, 6, 6, 84⟩,
  ⟨247, 37, 6, 8, 106⟩,
  ⟨247, 64, 6, 6, 52⟩,
  ⟨247, 66, 6, 8, 84⟩,
  ⟨247, 68, 6, 6, 84⟩,
  ⟨247, 80, 6, 6, 84⟩,
  ⟨247, 82, 6, 8, 106⟩,
  ⟨247, 84, 6, 8, 106⟩,
  ⟨247, 128, 6, 6, 52⟩,
  ⟨247, 129, 6, 8, 84⟩,
  ⟨247, 130, 6, 8, 84⟩,
  ⟨247, 132, 6, 6, 84⟩,
  ⟨247, 133, 6, 8, 106⟩,
  ⟨247, 144, 6, 6, 84⟩,
  ⟨247, 145, 6, 8, 106⟩,
  ⟨247, 146, 6, 8, 106⟩,
  ⟨247, 148, 6, 8, 106⟩,
  ⟨247, 149, 5, 10, 120⟩,
  ⟨247, 160, 6, 8, 84⟩,
  ⟨247, 161, 4, 10, 106⟩,
  ⟨247, 162, 4, 10, 104⟩,
  ⟨247, 164, 6, 8, 106⟩,
  ⟨247, 165, 4, 10, 116⟩,
  ⟨247, 192, 6, 8, 84⟩,
  ⟨247, 194, 4, 10, 106⟩,
  ⟨247, 196, 6, 8, 106⟩,
  ⟨247, 208, 6, 8, 106⟩,
  ⟨247, 210, 4, 10, 116⟩,
  ⟨247, 212, 5, 10, 120⟩,
  ⟨248, 8, 8, 8, 46⟩,
  ⟨248, 16, 8, 8, 46⟩,
  ⟨248, 32, 8, 8, 46⟩,
  ⟨248, 40, 8, 10, 72⟩,
  ⟨248, 64, 8, 8, 46⟩,
  ⟨248, 72, 8, 8, 72⟩,
  ⟨248, 80, 8, 10, 72⟩,
  ⟨248, 128, 8, 8, 46⟩,
  ⟨248, 136, 8, 10, 72⟩,
  ⟨248, 144, 8, 10, 72⟩,
  ⟨248, 160, 8, 10, 72⟩,
  ⟨248, 168, 8, 10, 86⟩,
  ⟨248, 192, 8, 10, 72⟩,
  ⟨248, 200, 8, 10, 84⟩,
  ⟨248, 208, 8, 10, 86⟩]

theorem erdos1011PriceS10A6L7EdgeRange247Keys : erdos1011PriceS10A6L7EdgeRange247Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange247Domain 247 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange247Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange247Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange247 {R J : Nat}
    (hR : 247 ≤ R ∧ R < 249) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange247Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange247Keys erdos1011PriceS10A6L7EdgeRange247Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange247
