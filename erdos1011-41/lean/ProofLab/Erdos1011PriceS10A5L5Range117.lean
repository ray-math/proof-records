import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range117Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range117Table : List Erdos1011PriceWitness := [
  ⟨117, 1, 10, 8, 50⟩,
  ⟨117, 4, 10, 6, 48⟩,
  ⟨117, 5, 10, 8, 80⟩,
  ⟨117, 16, 10, 8, 50⟩,
  ⟨117, 20, 10, 8, 80⟩,
  ⟨117, 32, 10, 10, 50⟩,
  ⟨117, 33, 8, 10, 80⟩,
  ⟨117, 36, 10, 10, 80⟩,
  ⟨117, 37, 8, 10, 90⟩,
  ⟨117, 48, 8, 10, 80⟩,
  ⟨117, 52, 8, 10, 90⟩,
  ⟨117, 64, 10, 10, 50⟩,
  ⟨117, 65, 8, 10, 80⟩,
  ⟨117, 68, 10, 10, 80⟩,
  ⟨117, 69, 8, 10, 90⟩,
  ⟨117, 80, 8, 10, 80⟩,
  ⟨117, 84, 8, 10, 90⟩,
  ⟨117, 96, 8, 10, 72⟩,
  ⟨117, 97, 6, 10, 80⟩,
  ⟨117, 100, 8, 10, 82⟩,
  ⟨117, 101, 8, 10, 74⟩,
  ⟨117, 112, 6, 10, 80⟩,
  ⟨117, 116, 8, 10, 74⟩,
  ⟨118, 2, 10, 8, 50⟩,
  ⟨118, 4, 10, 8, 50⟩,
  ⟨118, 16, 10, 6, 48⟩,
  ⟨118, 18, 10, 8, 80⟩,
  ⟨118, 20, 10, 8, 80⟩,
  ⟨118, 32, 10, 10, 50⟩,
  ⟨118, 34, 8, 10, 80⟩,
  ⟨118, 36, 8, 10, 80⟩,
  ⟨118, 48, 10, 10, 80⟩,
  ⟨118, 50, 8, 10, 90⟩,
  ⟨118, 52, 8, 10, 90⟩,
  ⟨118, 64, 10, 10, 50⟩,
  ⟨118, 66, 8, 10, 80⟩,
  ⟨118, 68, 8, 10, 80⟩,
  ⟨118, 80, 10, 10, 80⟩,
  ⟨118, 82, 8, 10, 90⟩,
  ⟨118, 84, 8, 10, 90⟩,
  ⟨118, 96, 8, 10, 72⟩,
  ⟨118, 98, 6, 10, 80⟩,
  ⟨118, 100, 6, 10, 80⟩,
  ⟨118, 112, 8, 10, 82⟩,
  ⟨118, 114, 8, 10, 74⟩,
  ⟨118, 116, 8, 10, 74⟩,
  ⟨119, 1, 8, 8, 56⟩,
  ⟨119, 2, 8, 8, 56⟩,
  ⟨119, 4, 8, 6, 56⟩,
  ⟨119, 5, 8, 8, 90⟩,
  ⟨119, 16, 8, 6, 56⟩,
  ⟨119, 18, 8, 8, 90⟩,
  ⟨119, 20, 8, 8, 90⟩,
  ⟨119, 32, 8, 8, 56⟩,
  ⟨119, 33, 8, 10, 88⟩,
  ⟨119, 34, 8, 10, 88⟩,
  ⟨119, 36, 8, 8, 90⟩,
  ⟨119, 37, 8, 10, 106⟩,
  ⟨119, 48, 8, 8, 90⟩,
  ⟨119, 50, 8, 10, 106⟩,
  ⟨119, 52, 8, 10, 108⟩,
  ⟨119, 64, 8, 8, 56⟩,
  ⟨119, 65, 8, 10, 88⟩,
  ⟨119, 66, 8, 10, 88⟩,
  ⟨119, 68, 8, 8, 90⟩,
  ⟨119, 69, 8, 10, 106⟩,
  ⟨119, 80, 8, 8, 90⟩,
  ⟨119, 82, 8, 10, 106⟩,
  ⟨119, 84, 8, 10, 108⟩,
  ⟨119, 96, 8, 10, 88⟩,
  ⟨119, 97, 6, 10, 100⟩,
  ⟨119, 98, 6, 10, 100⟩,
  ⟨119, 100, 8, 10, 106⟩,
  ⟨119, 101, 6, 10, 102⟩,
  ⟨119, 112, 8, 10, 106⟩,
  ⟨119, 114, 6, 10, 102⟩,
  ⟨119, 116, 8, 10, 108⟩]

theorem erdos1011PriceS10A5L5Range117Keys : erdos1011PriceS10A5L5Range117Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range117Domain 117 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range117Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range117Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range117 {R J : Nat}
    (hR : 117 ≤ R ∧ R < 120) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range117Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range117Keys erdos1011PriceS10A5L5Range117Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range117
