import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range270Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range270Table : List Erdos1011PriceWitness := [
  ⟨270, 2, 10, 10, 40⟩,
  ⟨270, 4, 10, 10, 40⟩,
  ⟨270, 8, 10, 10, 40⟩,
  ⟨270, 10, 10, 10, 60⟩,
  ⟨270, 256, 10, 10, 40⟩,
  ⟨270, 258, 10, 10, 60⟩,
  ⟨270, 260, 10, 10, 60⟩,
  ⟨270, 264, 10, 10, 60⟩,
  ⟨270, 266, 10, 10, 60⟩,
  ⟨271, 1, 10, 8, 50⟩,
  ⟨271, 2, 10, 10, 50⟩,
  ⟨271, 4, 10, 10, 50⟩,
  ⟨271, 5, 10, 10, 80⟩,
  ⟨271, 8, 10, 8, 50⟩,
  ⟨271, 9, 10, 10, 80⟩,
  ⟨271, 10, 10, 10, 80⟩,
  ⟨271, 256, 10, 10, 50⟩,
  ⟨271, 257, 10, 10, 80⟩,
  ⟨271, 258, 10, 10, 80⟩,
  ⟨271, 260, 10, 10, 80⟩,
  ⟨271, 261, 8, 10, 90⟩,
  ⟨271, 264, 10, 10, 80⟩,
  ⟨271, 265, 10, 10, 90⟩,
  ⟨271, 266, 8, 10, 90⟩,
  ⟨272, 16, 10, 10, 20⟩,
  ⟨272, 256, 10, 10, 20⟩,
  ⟨272, 272, 0, 10, 20⟩,
  ⟨273, 1, 10, 10, 30⟩,
  ⟨273, 16, 10, 10, 30⟩,
  ⟨273, 256, 10, 10, 30⟩,
  ⟨273, 257, 10, 10, 40⟩,
  ⟨273, 272, 10, 10, 40⟩,
  ⟨274, 2, 10, 10, 30⟩,
  ⟨274, 16, 10, 10, 30⟩,
  ⟨274, 18, 10, 10, 40⟩,
  ⟨274, 256, 10, 10, 30⟩,
  ⟨274, 258, 10, 10, 40⟩,
  ⟨274, 272, 10, 10, 40⟩,
  ⟨274, 274, 0, 10, 30⟩,
  ⟨275, 1, 10, 10, 40⟩,
  ⟨275, 2, 10, 10, 40⟩,
  ⟨275, 16, 10, 10, 40⟩,
  ⟨275, 18, 10, 10, 60⟩,
  ⟨275, 256, 10, 10, 40⟩,
  ⟨275, 257, 10, 10, 60⟩,
  ⟨275, 258, 10, 10, 60⟩,
  ⟨275, 272, 10, 10, 60⟩,
  ⟨275, 274, 10, 10, 60⟩,
  ⟨276, 4, 10, 10, 30⟩,
  ⟨276, 16, 10, 10, 30⟩,
  ⟨276, 20, 10, 10, 40⟩,
  ⟨276, 256, 10, 10, 30⟩,
  ⟨276, 260, 10, 10, 40⟩,
  ⟨276, 272, 10, 10, 40⟩,
  ⟨276, 276, 0, 10, 30⟩,
  ⟨277, 1, 10, 10, 40⟩,
  ⟨277, 4, 10, 8, 40⟩,
  ⟨277, 5, 10, 10, 60⟩,
  ⟨277, 16, 10, 10, 40⟩,
  ⟨277, 20, 10, 10, 60⟩,
  ⟨277, 256, 10, 10, 40⟩,
  ⟨277, 257, 10, 10, 60⟩,
  ⟨277, 260, 10, 10, 60⟩,
  ⟨277, 261, 10, 10, 60⟩,
  ⟨277, 272, 10, 10, 60⟩,
  ⟨277, 276, 10, 10, 60⟩,
  ⟨278, 2, 10, 10, 40⟩,
  ⟨278, 4, 10, 10, 40⟩,
  ⟨278, 16, 10, 8, 40⟩,
  ⟨278, 18, 10, 10, 60⟩,
  ⟨278, 20, 10, 10, 60⟩,
  ⟨278, 256, 10, 10, 40⟩,
  ⟨278, 258, 10, 10, 60⟩,
  ⟨278, 260, 10, 10, 60⟩,
  ⟨278, 272, 10, 10, 60⟩,
  ⟨278, 274, 10, 10, 60⟩,
  ⟨278, 276, 10, 10, 60⟩]

theorem erdos1011PriceS10A5L5Range270Keys : erdos1011PriceS10A5L5Range270Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range270Domain 270 9 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range270Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range270Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range270 {R J : Nat}
    (hR : 270 ≤ R ∧ R < 279) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range270Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range270Keys erdos1011PriceS10A5L5Range270Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range270
