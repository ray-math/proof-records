import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range231Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range231Table : List Erdos1011PriceWitness := [
  ⟨231, 1, 8, 8, 48⟩,
  ⟨231, 2, 8, 8, 48⟩,
  ⟨231, 4, 8, 6, 48⟩,
  ⟨231, 5, 6, 8, 80⟩,
  ⟨231, 32, 8, 6, 48⟩,
  ⟨231, 33, 6, 8, 80⟩,
  ⟨231, 34, 6, 8, 80⟩,
  ⟨231, 36, 6, 8, 80⟩,
  ⟨231, 37, 6, 8, 96⟩,
  ⟨231, 64, 8, 8, 48⟩,
  ⟨231, 66, 6, 8, 80⟩,
  ⟨231, 68, 6, 8, 80⟩,
  ⟨231, 128, 8, 8, 48⟩,
  ⟨231, 129, 6, 8, 80⟩,
  ⟨231, 130, 6, 8, 80⟩,
  ⟨231, 132, 6, 8, 80⟩,
  ⟨231, 133, 6, 10, 94⟩,
  ⟨231, 160, 6, 8, 80⟩,
  ⟨231, 161, 6, 10, 94⟩,
  ⟨231, 162, 6, 10, 94⟩,
  ⟨231, 164, 6, 8, 96⟩,
  ⟨231, 165, 6, 10, 96⟩,
  ⟨231, 192, 6, 8, 80⟩,
  ⟨231, 194, 6, 10, 92⟩,
  ⟨231, 196, 6, 10, 94⟩,
  ⟨232, 8, 10, 8, 38⟩,
  ⟨232, 32, 10, 8, 40⟩,
  ⟨232, 40, 10, 10, 60⟩,
  ⟨232, 64, 10, 10, 40⟩,
  ⟨232, 72, 10, 10, 60⟩,
  ⟨232, 128, 8, 10, 40⟩,
  ⟨232, 136, 8, 10, 58⟩,
  ⟨232, 160, 8, 10, 56⟩,
  ⟨232, 168, 8, 10, 58⟩,
  ⟨232, 192, 8, 10, 54⟩,
  ⟨232, 200, 8, 10, 56⟩,
  ⟨233, 1, 8, 8, 50⟩,
  ⟨233, 8, 10, 6, 48⟩,
  ⟨233, 9, 8, 8, 74⟩,
  ⟨233, 32, 10, 8, 48⟩,
  ⟨233, 33, 8, 8, 76⟩,
  ⟨233, 40, 8, 8, 76⟩,
  ⟨233, 41, 8, 10, 86⟩,
  ⟨233, 64, 8, 10, 48⟩,
  ⟨233, 72, 8, 10, 74⟩,
  ⟨233, 128, 8, 10, 48⟩,
  ⟨233, 129, 8, 10, 72⟩,
  ⟨233, 136, 8, 10, 74⟩,
  ⟨233, 137, 8, 10, 82⟩,
  ⟨233, 160, 8, 10, 74⟩,
  ⟨233, 161, 8, 10, 82⟩,
  ⟨233, 168, 8, 10, 84⟩,
  ⟨233, 169, 8, 10, 76⟩,
  ⟨233, 192, 8, 10, 70⟩,
  ⟨233, 200, 8, 10, 80⟩,
  ⟨234, 2, 10, 6, 48⟩,
  ⟨234, 8, 10, 6, 48⟩,
  ⟨234, 10, 10, 8, 76⟩,
  ⟨234, 32, 10, 8, 50⟩,
  ⟨234, 34, 8, 8, 78⟩,
  ⟨234, 40, 8, 8, 80⟩,
  ⟨234, 42, 8, 8, 90⟩,
  ⟨234, 64, 10, 8, 50⟩,
  ⟨234, 66, 8, 8, 80⟩,
  ⟨234, 72, 8, 8, 78⟩,
  ⟨234, 74, 8, 8, 90⟩,
  ⟨234, 128, 8, 10, 46⟩,
  ⟨234, 130, 8, 10, 72⟩,
  ⟨234, 136, 8, 10, 72⟩,
  ⟨234, 138, 8, 10, 82⟩,
  ⟨234, 160, 8, 10, 70⟩,
  ⟨234, 162, 6, 10, 80⟩,
  ⟨234, 168, 6, 10, 80⟩,
  ⟨234, 170, 8, 10, 74⟩,
  ⟨234, 192, 8, 10, 70⟩,
  ⟨234, 194, 6, 10, 80⟩,
  ⟨234, 200, 6, 10, 80⟩,
  ⟨234, 202, 8, 10, 74⟩]

theorem erdos1011PriceS10A5L7Range231Keys : erdos1011PriceS10A5L7Range231Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range231Domain 231 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range231Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range231Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range231 {R J : Nat}
    (hR : 231 ≤ R ∧ R < 235) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range231Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range231Keys erdos1011PriceS10A5L7Range231Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range231
