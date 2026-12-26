import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range271Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range271Table : List Erdos1011PriceWitness := [
  ⟨271, 1, 8, 8, 46⟩,
  ⟨271, 2, 8, 8, 46⟩,
  ⟨271, 4, 8, 8, 46⟩,
  ⟨271, 5, 8, 10, 72⟩,
  ⟨271, 8, 8, 8, 46⟩,
  ⟨271, 9, 8, 8, 72⟩,
  ⟨271, 10, 8, 10, 72⟩,
  ⟨271, 256, 8, 8, 46⟩,
  ⟨271, 257, 8, 10, 72⟩,
  ⟨271, 258, 8, 10, 70⟩,
  ⟨271, 260, 8, 10, 70⟩,
  ⟨271, 261, 8, 10, 80⟩,
  ⟨271, 264, 8, 10, 72⟩,
  ⟨271, 265, 8, 10, 82⟩,
  ⟨271, 266, 8, 10, 80⟩,
  ⟨272, 16, 10, 10, 20⟩,
  ⟨272, 256, 10, 10, 20⟩,
  ⟨272, 272, 0, 10, 20⟩,
  ⟨273, 1, 10, 10, 30⟩,
  ⟨273, 16, 10, 10, 30⟩,
  ⟨273, 17, 10, 10, 40⟩,
  ⟨273, 256, 10, 10, 30⟩,
  ⟨273, 257, 8, 10, 40⟩,
  ⟨273, 272, 8, 10, 40⟩,
  ⟨273, 273, 0, 10, 30⟩,
  ⟨274, 2, 10, 10, 30⟩,
  ⟨274, 16, 10, 10, 30⟩,
  ⟨274, 18, 10, 10, 40⟩,
  ⟨274, 256, 10, 10, 30⟩,
  ⟨274, 258, 8, 10, 40⟩,
  ⟨274, 272, 8, 10, 40⟩,
  ⟨274, 274, 0, 10, 30⟩,
  ⟨275, 1, 10, 10, 40⟩,
  ⟨275, 2, 10, 10, 40⟩,
  ⟨275, 16, 10, 8, 40⟩,
  ⟨275, 17, 10, 10, 60⟩,
  ⟨275, 18, 10, 10, 60⟩,
  ⟨275, 256, 10, 10, 40⟩,
  ⟨275, 257, 8, 10, 58⟩,
  ⟨275, 258, 8, 10, 58⟩,
  ⟨275, 272, 8, 10, 60⟩,
  ⟨275, 273, 8, 10, 58⟩,
  ⟨275, 274, 8, 10, 58⟩,
  ⟨276, 4, 10, 8, 30⟩,
  ⟨276, 16, 10, 8, 30⟩,
  ⟨276, 20, 10, 10, 40⟩,
  ⟨276, 256, 8, 10, 30⟩,
  ⟨276, 260, 8, 10, 38⟩,
  ⟨276, 272, 8, 10, 38⟩,
  ⟨276, 276, 0, 10, 30⟩,
  ⟨277, 1, 10, 8, 40⟩,
  ⟨277, 4, 10, 8, 38⟩,
  ⟨277, 5, 10, 8, 60⟩,
  ⟨277, 16, 10, 8, 40⟩,
  ⟨277, 17, 10, 8, 60⟩,
  ⟨277, 20, 10, 8, 60⟩,
  ⟨277, 21, 10, 10, 60⟩,
  ⟨277, 256, 8, 10, 38⟩,
  ⟨277, 257, 8, 10, 54⟩,
  ⟨277, 260, 8, 10, 56⟩,
  ⟨277, 261, 8, 10, 56⟩,
  ⟨277, 272, 8, 10, 54⟩,
  ⟨277, 273, 6, 10, 52⟩,
  ⟨277, 276, 8, 10, 56⟩,
  ⟨277, 277, 0, 10, 40⟩,
  ⟨278, 2, 10, 10, 40⟩,
  ⟨278, 4, 10, 8, 40⟩,
  ⟨278, 16, 10, 8, 38⟩,
  ⟨278, 18, 10, 10, 60⟩,
  ⟨278, 20, 10, 10, 60⟩,
  ⟨278, 256, 8, 10, 40⟩,
  ⟨278, 258, 8, 10, 54⟩,
  ⟨278, 260, 8, 10, 56⟩,
  ⟨278, 272, 8, 10, 58⟩,
  ⟨278, 274, 8, 10, 56⟩,
  ⟨278, 276, 8, 10, 58⟩]

theorem erdos1011PriceS10A5L7Range271Keys : erdos1011PriceS10A5L7Range271Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range271Domain 271 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range271Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range271Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range271 {R J : Nat}
    (hR : 271 ≤ R ∧ R < 279) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range271Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range271Keys erdos1011PriceS10A5L7Range271Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range271
