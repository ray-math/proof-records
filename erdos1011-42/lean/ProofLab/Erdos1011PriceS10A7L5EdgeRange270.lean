import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange270Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange270Table : List Erdos1011PriceWitness := [
  ⟨270, 2, 10, 10, 52⟩,
  ⟨270, 4, 10, 12, 50⟩,
  ⟨270, 8, 10, 10, 52⟩,
  ⟨270, 10, 10, 12, 72⟩,
  ⟨270, 256, 10, 12, 50⟩,
  ⟨270, 258, 10, 12, 72⟩,
  ⟨270, 260, 10, 12, 72⟩,
  ⟨270, 264, 10, 12, 72⟩,
  ⟨270, 266, 10, 12, 76⟩,
  ⟨271, 1, 10, 8, 56⟩,
  ⟨271, 2, 10, 10, 56⟩,
  ⟨271, 4, 10, 10, 56⟩,
  ⟨271, 5, 10, 10, 88⟩,
  ⟨271, 8, 10, 8, 56⟩,
  ⟨271, 9, 10, 10, 88⟩,
  ⟨271, 10, 10, 10, 88⟩,
  ⟨271, 256, 10, 10, 56⟩,
  ⟨271, 257, 10, 10, 88⟩,
  ⟨271, 258, 10, 12, 88⟩,
  ⟨271, 260, 10, 12, 88⟩,
  ⟨271, 261, 10, 12, 102⟩,
  ⟨271, 264, 10, 10, 88⟩,
  ⟨271, 265, 10, 12, 102⟩,
  ⟨271, 266, 10, 12, 102⟩,
  ⟨272, 16, 10, 12, 66⟩,
  ⟨272, 256, 10, 14, 28⟩,
  ⟨272, 272, 0, 14, 28⟩,
  ⟨273, 1, 10, 12, 54⟩,
  ⟨273, 16, 10, 12, 54⟩,
  ⟨273, 256, 10, 12, 42⟩,
  ⟨273, 257, 10, 14, 52⟩,
  ⟨273, 272, 10, 14, 52⟩,
  ⟨274, 2, 10, 10, 64⟩,
  ⟨274, 16, 10, 10, 64⟩,
  ⟨274, 18, 10, 12, 74⟩,
  ⟨274, 256, 10, 14, 38⟩,
  ⟨274, 258, 10, 14, 50⟩,
  ⟨274, 272, 10, 14, 50⟩,
  ⟨274, 274, 0, 14, 42⟩,
  ⟨275, 1, 10, 12, 50⟩,
  ⟨275, 2, 10, 10, 52⟩,
  ⟨275, 16, 10, 10, 52⟩,
  ⟨275, 18, 10, 12, 72⟩,
  ⟨275, 256, 10, 12, 50⟩,
  ⟨275, 257, 10, 12, 72⟩,
  ⟨275, 258, 10, 12, 72⟩,
  ⟨275, 272, 10, 12, 72⟩,
  ⟨275, 274, 10, 12, 76⟩,
  ⟨276, 4, 10, 10, 64⟩,
  ⟨276, 16, 10, 10, 64⟩,
  ⟨276, 20, 10, 12, 74⟩,
  ⟨276, 256, 10, 14, 38⟩,
  ⟨276, 260, 10, 14, 50⟩,
  ⟨276, 272, 10, 14, 50⟩,
  ⟨276, 276, 0, 14, 42⟩,
  ⟨277, 1, 10, 10, 60⟩,
  ⟨277, 4, 10, 8, 60⟩,
  ⟨277, 5, 10, 10, 82⟩,
  ⟨277, 16, 10, 10, 60⟩,
  ⟨277, 20, 10, 10, 82⟩,
  ⟨277, 256, 10, 12, 48⟩,
  ⟨277, 257, 10, 12, 70⟩,
  ⟨277, 260, 10, 12, 70⟩,
  ⟨277, 261, 10, 12, 74⟩,
  ⟨277, 272, 10, 12, 70⟩,
  ⟨277, 276, 10, 12, 74⟩,
  ⟨278, 2, 10, 10, 60⟩,
  ⟨278, 4, 10, 10, 60⟩,
  ⟨278, 16, 10, 8, 60⟩,
  ⟨278, 18, 10, 10, 82⟩,
  ⟨278, 20, 10, 10, 82⟩,
  ⟨278, 256, 10, 12, 48⟩,
  ⟨278, 258, 10, 12, 70⟩,
  ⟨278, 260, 10, 12, 70⟩,
  ⟨278, 272, 10, 12, 70⟩,
  ⟨278, 274, 10, 12, 74⟩,
  ⟨278, 276, 10, 12, 74⟩]

theorem erdos1011PriceS10A7L5EdgeRange270Keys : erdos1011PriceS10A7L5EdgeRange270Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange270Domain 270 9 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange270Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange270Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange270 {R J : Nat}
    (hR : 270 ≤ R ∧ R < 279) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange270Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange270Keys erdos1011PriceS10A7L5EdgeRange270Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange270
