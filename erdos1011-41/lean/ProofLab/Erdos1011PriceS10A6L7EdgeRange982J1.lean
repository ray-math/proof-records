import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange982J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (848 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange982J1Table : List Erdos1011PriceWitness := [
  ⟨982, 848, 4, 8, 96⟩,
  ⟨982, 850, 4, 8, 100⟩,
  ⟨982, 852, 4, 8, 100⟩,
  ⟨982, 896, 2, 10, 80⟩,
  ⟨982, 898, 2, 10, 82⟩,
  ⟨982, 900, 2, 10, 82⟩,
  ⟨982, 912, 2, 10, 86⟩,
  ⟨982, 914, 2, 10, 84⟩,
  ⟨982, 916, 2, 10, 88⟩,
  ⟨982, 960, 2, 10, 86⟩,
  ⟨982, 962, 2, 10, 88⟩,
  ⟨982, 964, 2, 10, 84⟩,
  ⟨982, 976, 2, 10, 88⟩,
  ⟨982, 978, 0, 12, 88⟩,
  ⟨982, 980, 0, 12, 88⟩]

theorem erdos1011PriceS10A6L7EdgeRange982J1Keys : erdos1011PriceS10A6L7EdgeRange982J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange982J1Domain 982 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange982J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange982J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange982J1 {R J : Nat}
    (hR : 982 ≤ R ∧ R < 983) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 848 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange982J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange982J1Keys erdos1011PriceS10A6L7EdgeRange982J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange982J1
