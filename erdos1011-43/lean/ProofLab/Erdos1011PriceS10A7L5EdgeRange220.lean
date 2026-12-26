import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange220Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange220Table : List Erdos1011PriceWitness := [
  ⟨220, 4, 10, 8, 50⟩,
  ⟨220, 8, 10, 10, 50⟩,
  ⟨220, 16, 10, 8, 50⟩,
  ⟨220, 20, 8, 10, 80⟩,
  ⟨220, 64, 10, 10, 50⟩,
  ⟨220, 68, 8, 10, 80⟩,
  ⟨220, 72, 8, 10, 80⟩,
  ⟨220, 80, 8, 10, 80⟩,
  ⟨220, 84, 8, 10, 92⟩,
  ⟨220, 128, 10, 10, 50⟩,
  ⟨220, 132, 8, 10, 80⟩,
  ⟨220, 136, 8, 10, 80⟩,
  ⟨220, 144, 8, 10, 80⟩,
  ⟨220, 148, 8, 10, 92⟩,
  ⟨220, 192, 8, 10, 80⟩,
  ⟨220, 196, 8, 12, 92⟩,
  ⟨220, 200, 8, 12, 92⟩,
  ⟨220, 208, 8, 12, 92⟩,
  ⟨220, 212, 8, 12, 90⟩,
  ⟨221, 1, 8, 6, 56⟩,
  ⟨221, 4, 8, 6, 56⟩,
  ⟨221, 5, 8, 8, 90⟩,
  ⟨221, 8, 8, 8, 56⟩,
  ⟨221, 9, 8, 8, 90⟩,
  ⟨221, 16, 8, 8, 56⟩,
  ⟨221, 20, 8, 8, 90⟩,
  ⟨221, 64, 8, 8, 56⟩,
  ⟨221, 65, 8, 8, 90⟩,
  ⟨221, 68, 8, 8, 90⟩,
  ⟨221, 69, 8, 10, 110⟩,
  ⟨221, 72, 8, 10, 90⟩,
  ⟨221, 73, 8, 10, 110⟩,
  ⟨221, 80, 8, 10, 90⟩,
  ⟨221, 84, 8, 10, 110⟩,
  ⟨221, 128, 8, 8, 56⟩,
  ⟨221, 129, 8, 8, 90⟩,
  ⟨221, 132, 8, 8, 90⟩,
  ⟨221, 133, 8, 10, 110⟩,
  ⟨221, 136, 8, 10, 90⟩,
  ⟨221, 137, 8, 10, 110⟩,
  ⟨221, 144, 8, 10, 90⟩,
  ⟨221, 148, 8, 10, 110⟩,
  ⟨221, 192, 8, 10, 90⟩,
  ⟨221, 193, 8, 10, 110⟩,
  ⟨221, 196, 8, 10, 110⟩,
  ⟨221, 197, 8, 12, 118⟩,
  ⟨221, 200, 6, 12, 108⟩,
  ⟨221, 201, 6, 12, 114⟩,
  ⟨221, 208, 6, 12, 108⟩,
  ⟨221, 212, 6, 12, 114⟩]

theorem erdos1011PriceS10A7L5EdgeRange220Keys : erdos1011PriceS10A7L5EdgeRange220Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange220Domain 220 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange220Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange220Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange220 {R J : Nat}
    (hR : 220 ≤ R ∧ R < 222) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange220Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange220Keys erdos1011PriceS10A7L5EdgeRange220Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange220
