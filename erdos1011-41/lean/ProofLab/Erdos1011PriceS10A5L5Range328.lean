import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range328Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range328Table : List Erdos1011PriceWitness := [
  ⟨328, 8, 10, 10, 30⟩,
  ⟨328, 64, 10, 10, 30⟩,
  ⟨328, 72, 10, 10, 40⟩,
  ⟨328, 256, 10, 10, 30⟩,
  ⟨328, 264, 10, 10, 40⟩,
  ⟨328, 320, 8, 10, 40⟩,
  ⟨328, 328, 0, 10, 30⟩,
  ⟨329, 1, 10, 8, 40⟩,
  ⟨329, 8, 10, 8, 40⟩,
  ⟨329, 9, 10, 10, 60⟩,
  ⟨329, 64, 10, 10, 40⟩,
  ⟨329, 65, 10, 10, 60⟩,
  ⟨329, 72, 10, 10, 60⟩,
  ⟨329, 73, 10, 10, 60⟩,
  ⟨329, 256, 10, 10, 40⟩,
  ⟨329, 257, 10, 10, 60⟩,
  ⟨329, 264, 10, 10, 60⟩,
  ⟨329, 265, 10, 10, 60⟩,
  ⟨329, 320, 8, 10, 56⟩,
  ⟨329, 321, 8, 10, 56⟩,
  ⟨329, 328, 8, 10, 56⟩,
  ⟨329, 329, 0, 10, 40⟩,
  ⟨330, 2, 10, 8, 40⟩,
  ⟨330, 8, 10, 8, 40⟩,
  ⟨330, 10, 10, 10, 60⟩,
  ⟨330, 64, 10, 10, 40⟩,
  ⟨330, 66, 10, 10, 60⟩,
  ⟨330, 72, 10, 10, 60⟩,
  ⟨330, 74, 10, 10, 60⟩,
  ⟨330, 256, 10, 10, 40⟩,
  ⟨330, 258, 10, 10, 60⟩,
  ⟨330, 264, 10, 10, 60⟩,
  ⟨330, 266, 10, 10, 60⟩,
  ⟨330, 320, 8, 10, 56⟩,
  ⟨330, 322, 8, 10, 56⟩,
  ⟨330, 328, 8, 10, 56⟩,
  ⟨330, 330, 0, 10, 40⟩,
  ⟨331, 1, 10, 8, 50⟩,
  ⟨331, 2, 10, 8, 50⟩,
  ⟨331, 8, 10, 6, 48⟩,
  ⟨331, 9, 10, 8, 80⟩,
  ⟨331, 10, 10, 8, 80⟩,
  ⟨331, 64, 10, 10, 50⟩,
  ⟨331, 65, 8, 10, 80⟩,
  ⟨331, 66, 8, 10, 80⟩,
  ⟨331, 72, 10, 10, 80⟩,
  ⟨331, 73, 8, 10, 90⟩,
  ⟨331, 74, 8, 10, 90⟩,
  ⟨331, 256, 10, 10, 50⟩,
  ⟨331, 257, 8, 10, 80⟩,
  ⟨331, 258, 8, 10, 80⟩,
  ⟨331, 264, 10, 10, 80⟩,
  ⟨331, 265, 8, 10, 90⟩,
  ⟨331, 266, 8, 10, 90⟩,
  ⟨331, 320, 8, 10, 72⟩,
  ⟨331, 321, 6, 10, 80⟩,
  ⟨331, 322, 6, 10, 80⟩,
  ⟨331, 328, 8, 10, 82⟩,
  ⟨331, 329, 8, 10, 74⟩,
  ⟨331, 330, 8, 10, 74⟩,
  ⟨332, 4, 10, 10, 40⟩,
  ⟨332, 8, 10, 10, 40⟩,
  ⟨332, 64, 10, 10, 40⟩,
  ⟨332, 68, 10, 10, 60⟩,
  ⟨332, 72, 10, 10, 60⟩,
  ⟨332, 256, 10, 10, 40⟩,
  ⟨332, 260, 10, 10, 60⟩,
  ⟨332, 264, 10, 10, 60⟩,
  ⟨332, 320, 8, 10, 60⟩,
  ⟨332, 324, 8, 10, 58⟩,
  ⟨332, 328, 8, 10, 58⟩]

theorem erdos1011PriceS10A5L5Range328Keys : erdos1011PriceS10A5L5Range328Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range328Domain 328 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range328Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range328Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range328 {R J : Nat}
    (hR : 328 ≤ R ∧ R < 333) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range328Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range328Keys erdos1011PriceS10A5L5Range328Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range328
