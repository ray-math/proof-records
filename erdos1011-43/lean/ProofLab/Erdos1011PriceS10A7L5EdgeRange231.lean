import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange231Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange231Table : List Erdos1011PriceWitness := [
  ⟨231, 1, 8, 6, 48⟩,
  ⟨231, 2, 8, 8, 48⟩,
  ⟨231, 4, 8, 6, 48⟩,
  ⟨231, 5, 6, 8, 80⟩,
  ⟨231, 32, 8, 8, 48⟩,
  ⟨231, 33, 6, 8, 80⟩,
  ⟨231, 34, 6, 8, 80⟩,
  ⟨231, 36, 6, 8, 80⟩,
  ⟨231, 37, 6, 8, 96⟩,
  ⟨231, 64, 8, 8, 48⟩,
  ⟨231, 65, 6, 8, 80⟩,
  ⟨231, 66, 6, 8, 80⟩,
  ⟨231, 68, 6, 8, 80⟩,
  ⟨231, 69, 6, 8, 96⟩,
  ⟨231, 96, 6, 8, 80⟩,
  ⟨231, 97, 6, 10, 96⟩,
  ⟨231, 98, 6, 10, 96⟩,
  ⟨231, 100, 6, 10, 96⟩,
  ⟨231, 101, 6, 10, 102⟩,
  ⟨231, 128, 8, 8, 48⟩,
  ⟨231, 129, 6, 8, 80⟩,
  ⟨231, 130, 6, 8, 80⟩,
  ⟨231, 132, 6, 8, 80⟩,
  ⟨231, 133, 6, 8, 96⟩,
  ⟨231, 160, 6, 8, 80⟩,
  ⟨231, 161, 6, 10, 96⟩,
  ⟨231, 162, 6, 10, 96⟩,
  ⟨231, 164, 6, 10, 96⟩,
  ⟨231, 165, 6, 10, 102⟩,
  ⟨231, 192, 6, 8, 80⟩,
  ⟨231, 193, 6, 10, 96⟩,
  ⟨231, 194, 6, 10, 96⟩,
  ⟨231, 196, 6, 10, 96⟩,
  ⟨231, 197, 6, 10, 102⟩,
  ⟨231, 224, 6, 10, 96⟩,
  ⟨231, 225, 6, 12, 104⟩,
  ⟨231, 226, 4, 12, 104⟩,
  ⟨231, 228, 6, 12, 104⟩,
  ⟨231, 229, 6, 12, 100⟩,
  ⟨232, 8, 10, 8, 38⟩,
  ⟨232, 32, 10, 10, 40⟩,
  ⟨232, 40, 10, 10, 60⟩,
  ⟨232, 64, 10, 10, 40⟩,
  ⟨232, 72, 10, 10, 60⟩,
  ⟨232, 96, 8, 12, 62⟩,
  ⟨232, 104, 8, 12, 66⟩,
  ⟨232, 128, 10, 10, 40⟩,
  ⟨232, 136, 10, 10, 60⟩,
  ⟨232, 160, 8, 12, 62⟩,
  ⟨232, 168, 8, 12, 66⟩,
  ⟨232, 192, 8, 12, 62⟩,
  ⟨232, 200, 8, 12, 66⟩,
  ⟨232, 224, 6, 12, 64⟩,
  ⟨232, 232, 0, 14, 56⟩]

theorem erdos1011PriceS10A7L5EdgeRange231Keys : erdos1011PriceS10A7L5EdgeRange231Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange231Domain 231 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange231Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange231Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange231 {R J : Nat}
    (hR : 231 ≤ R ∧ R < 233) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange231Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange231Keys erdos1011PriceS10A7L5EdgeRange231Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange231
