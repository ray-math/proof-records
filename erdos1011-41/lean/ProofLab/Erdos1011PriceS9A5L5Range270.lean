import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range270Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range270Table : List Erdos1011PriceWitness := [
  ⟨270, 2, 10, 8, 40⟩,
  ⟨270, 4, 10, 10, 40⟩,
  ⟨270, 8, 10, 8, 40⟩,
  ⟨270, 10, 8, 10, 60⟩,
  ⟨270, 256, 10, 10, 40⟩,
  ⟨270, 258, 8, 10, 58⟩,
  ⟨270, 260, 8, 10, 56⟩,
  ⟨270, 264, 8, 10, 58⟩,
  ⟨270, 266, 8, 10, 58⟩,
  ⟨271, 1, 8, 6, 46⟩,
  ⟨271, 2, 8, 8, 46⟩,
  ⟨271, 4, 8, 8, 46⟩,
  ⟨271, 5, 8, 8, 72⟩,
  ⟨271, 8, 8, 6, 46⟩,
  ⟨271, 9, 8, 8, 72⟩,
  ⟨271, 10, 8, 8, 72⟩,
  ⟨271, 256, 8, 8, 46⟩,
  ⟨271, 257, 8, 8, 72⟩,
  ⟨271, 258, 8, 10, 70⟩,
  ⟨271, 260, 8, 10, 70⟩,
  ⟨271, 261, 6, 10, 80⟩,
  ⟨271, 264, 8, 8, 72⟩,
  ⟨271, 265, 8, 10, 82⟩,
  ⟨271, 266, 6, 10, 80⟩,
  ⟨272, 16, 10, 10, 20⟩,
  ⟨272, 256, 10, 10, 20⟩,
  ⟨272, 272, 0, 10, 20⟩,
  ⟨273, 1, 10, 10, 30⟩,
  ⟨273, 16, 10, 10, 30⟩,
  ⟨273, 256, 10, 10, 30⟩,
  ⟨273, 257, 8, 10, 40⟩,
  ⟨273, 272, 8, 10, 40⟩,
  ⟨274, 2, 10, 8, 30⟩,
  ⟨274, 16, 10, 8, 30⟩,
  ⟨274, 18, 10, 10, 40⟩,
  ⟨274, 256, 8, 10, 30⟩,
  ⟨274, 258, 8, 10, 38⟩,
  ⟨274, 272, 8, 10, 38⟩,
  ⟨274, 274, 0, 10, 30⟩,
  ⟨275, 1, 10, 10, 40⟩,
  ⟨275, 2, 10, 8, 40⟩,
  ⟨275, 16, 10, 8, 40⟩,
  ⟨275, 18, 8, 10, 60⟩,
  ⟨275, 256, 10, 10, 40⟩,
  ⟨275, 257, 8, 10, 56⟩,
  ⟨275, 258, 8, 10, 58⟩,
  ⟨275, 272, 8, 10, 58⟩,
  ⟨275, 274, 8, 10, 58⟩,
  ⟨276, 4, 10, 8, 30⟩,
  ⟨276, 16, 10, 8, 30⟩,
  ⟨276, 20, 10, 10, 40⟩,
  ⟨276, 256, 8, 10, 30⟩,
  ⟨276, 260, 8, 10, 38⟩,
  ⟨276, 272, 8, 10, 38⟩,
  ⟨276, 276, 0, 10, 30⟩,
  ⟨277, 1, 10, 8, 40⟩,
  ⟨277, 4, 10, 6, 38⟩,
  ⟨277, 5, 10, 8, 60⟩,
  ⟨277, 16, 10, 8, 40⟩,
  ⟨277, 20, 10, 8, 60⟩,
  ⟨277, 256, 8, 10, 38⟩,
  ⟨277, 257, 8, 10, 54⟩,
  ⟨277, 260, 8, 10, 56⟩,
  ⟨277, 261, 8, 10, 56⟩,
  ⟨277, 272, 8, 10, 54⟩,
  ⟨277, 276, 8, 10, 56⟩,
  ⟨278, 2, 10, 8, 40⟩,
  ⟨278, 4, 10, 8, 40⟩,
  ⟨278, 16, 10, 6, 38⟩,
  ⟨278, 18, 10, 8, 60⟩,
  ⟨278, 20, 10, 8, 60⟩,
  ⟨278, 256, 8, 10, 38⟩,
  ⟨278, 258, 8, 10, 54⟩,
  ⟨278, 260, 8, 10, 54⟩,
  ⟨278, 272, 8, 10, 56⟩,
  ⟨278, 274, 8, 10, 56⟩,
  ⟨278, 276, 8, 10, 56⟩]

theorem erdos1011PriceS9A5L5Range270Keys : erdos1011PriceS9A5L5Range270Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range270Domain 270 9 := by decide +kernel

theorem erdos1011PriceS9A5L5Range270Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range270Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range270 {R J : Nat}
    (hR : 270 ≤ R ∧ R < 279) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range270Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range270Keys erdos1011PriceS9A5L5Range270Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range270
