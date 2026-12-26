import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range279Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range279Table : List Erdos1011PriceWitness := [
  ⟨279, 1, 8, 8, 50⟩,
  ⟨279, 2, 8, 10, 48⟩,
  ⟨279, 4, 10, 8, 48⟩,
  ⟨279, 5, 8, 8, 76⟩,
  ⟨279, 16, 10, 6, 48⟩,
  ⟨279, 17, 8, 8, 74⟩,
  ⟨279, 18, 8, 10, 74⟩,
  ⟨279, 20, 8, 8, 76⟩,
  ⟨279, 21, 8, 10, 86⟩,
  ⟨279, 256, 8, 10, 48⟩,
  ⟨279, 257, 8, 10, 72⟩,
  ⟨279, 258, 8, 10, 70⟩,
  ⟨279, 260, 8, 10, 74⟩,
  ⟨279, 261, 8, 10, 82⟩,
  ⟨279, 272, 8, 10, 74⟩,
  ⟨279, 273, 8, 10, 82⟩,
  ⟨279, 274, 8, 10, 80⟩,
  ⟨279, 276, 8, 10, 84⟩,
  ⟨279, 277, 8, 10, 76⟩,
  ⟨280, 8, 10, 10, 30⟩,
  ⟨280, 16, 10, 10, 30⟩,
  ⟨280, 256, 10, 10, 30⟩,
  ⟨280, 264, 10, 10, 40⟩,
  ⟨280, 272, 10, 10, 40⟩,
  ⟨281, 1, 10, 8, 40⟩,
  ⟨281, 8, 10, 10, 40⟩,
  ⟨281, 9, 10, 10, 60⟩,
  ⟨281, 16, 10, 10, 40⟩,
  ⟨281, 17, 10, 10, 60⟩,
  ⟨281, 256, 10, 10, 40⟩,
  ⟨281, 257, 8, 10, 60⟩,
  ⟨281, 264, 8, 10, 58⟩,
  ⟨281, 265, 8, 10, 58⟩,
  ⟨281, 272, 8, 10, 58⟩,
  ⟨281, 273, 8, 10, 58⟩,
  ⟨282, 2, 10, 8, 38⟩,
  ⟨282, 8, 10, 8, 40⟩,
  ⟨282, 10, 10, 10, 60⟩,
  ⟨282, 16, 10, 10, 40⟩,
  ⟨282, 18, 10, 10, 60⟩,
  ⟨282, 256, 8, 10, 40⟩,
  ⟨282, 258, 8, 10, 58⟩,
  ⟨282, 264, 8, 10, 56⟩,
  ⟨282, 266, 8, 10, 58⟩,
  ⟨282, 272, 8, 10, 54⟩,
  ⟨282, 274, 8, 10, 56⟩,
  ⟨283, 1, 8, 8, 48⟩,
  ⟨283, 2, 8, 8, 48⟩,
  ⟨283, 8, 8, 8, 48⟩,
  ⟨283, 9, 8, 8, 74⟩,
  ⟨283, 10, 8, 8, 76⟩,
  ⟨283, 16, 8, 8, 48⟩,
  ⟨283, 17, 8, 10, 72⟩,
  ⟨283, 18, 8, 8, 74⟩,
  ⟨283, 256, 8, 10, 46⟩,
  ⟨283, 257, 8, 10, 70⟩,
  ⟨283, 258, 8, 10, 72⟩,
  ⟨283, 264, 8, 10, 72⟩,
  ⟨283, 265, 8, 10, 80⟩,
  ⟨283, 266, 8, 10, 82⟩,
  ⟨283, 272, 8, 10, 70⟩,
  ⟨283, 273, 6, 10, 74⟩,
  ⟨283, 274, 8, 10, 80⟩,
  ⟨284, 4, 10, 8, 40⟩,
  ⟨284, 8, 10, 10, 40⟩,
  ⟨284, 16, 10, 8, 40⟩,
  ⟨284, 20, 10, 10, 60⟩,
  ⟨284, 256, 10, 10, 40⟩,
  ⟨284, 260, 8, 10, 60⟩,
  ⟨284, 264, 8, 10, 56⟩,
  ⟨284, 272, 8, 10, 60⟩,
  ⟨284, 276, 8, 10, 60⟩]

theorem erdos1011PriceS10A5L7Range279Keys : erdos1011PriceS10A5L7Range279Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range279Domain 279 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range279Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range279Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range279 {R J : Nat}
    (hR : 279 ≤ R ∧ R < 285) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range279Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range279Keys erdos1011PriceS10A5L7Range279Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range279
