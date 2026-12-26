import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range231Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range231Table : List Erdos1011PriceWitness := [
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
  ⟨231, 97, 6, 10, 94⟩,
  ⟨231, 98, 6, 10, 92⟩,
  ⟨231, 100, 6, 10, 94⟩,
  ⟨231, 101, 6, 10, 96⟩,
  ⟨231, 128, 8, 8, 48⟩,
  ⟨231, 129, 6, 8, 80⟩,
  ⟨231, 130, 6, 8, 80⟩,
  ⟨231, 132, 6, 8, 80⟩,
  ⟨231, 133, 6, 8, 96⟩,
  ⟨231, 160, 6, 8, 80⟩,
  ⟨231, 161, 6, 10, 94⟩,
  ⟨231, 162, 6, 10, 92⟩,
  ⟨231, 164, 6, 10, 94⟩,
  ⟨231, 165, 6, 10, 96⟩,
  ⟨231, 192, 6, 8, 80⟩,
  ⟨231, 193, 6, 10, 94⟩,
  ⟨231, 194, 6, 10, 92⟩,
  ⟨231, 196, 6, 10, 94⟩,
  ⟨231, 197, 6, 10, 96⟩,
  ⟨231, 224, 6, 10, 92⟩,
  ⟨231, 225, 6, 10, 94⟩,
  ⟨231, 226, 4, 10, 92⟩,
  ⟨231, 228, 6, 10, 94⟩,
  ⟨231, 229, 6, 10, 84⟩,
  ⟨232, 8, 10, 8, 38⟩,
  ⟨232, 32, 10, 10, 40⟩,
  ⟨232, 40, 10, 10, 60⟩,
  ⟨232, 64, 10, 10, 40⟩,
  ⟨232, 72, 10, 10, 60⟩,
  ⟨232, 96, 8, 10, 58⟩,
  ⟨232, 104, 8, 10, 60⟩,
  ⟨232, 128, 10, 10, 40⟩,
  ⟨232, 136, 10, 10, 60⟩,
  ⟨232, 160, 8, 10, 58⟩,
  ⟨232, 168, 8, 10, 60⟩,
  ⟨232, 192, 8, 10, 58⟩,
  ⟨232, 200, 8, 10, 60⟩,
  ⟨232, 224, 6, 10, 52⟩,
  ⟨232, 232, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range231Keys : erdos1011PriceS10A5L5Range231Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range231Domain 231 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range231Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range231Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range231 {R J : Nat}
    (hR : 231 ≤ R ∧ R < 233) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range231Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range231Keys erdos1011PriceS10A5L5Range231Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range231
