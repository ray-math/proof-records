import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange270Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange270Table : List Erdos1011PriceWitness := [
  ⟨270, 2, 10, 8, 40⟩,
  ⟨270, 4, 10, 10, 40⟩,
  ⟨270, 8, 10, 8, 40⟩,
  ⟨270, 10, 8, 10, 60⟩,
  ⟨270, 256, 10, 10, 40⟩,
  ⟨270, 258, 8, 10, 60⟩,
  ⟨270, 260, 8, 10, 60⟩,
  ⟨270, 264, 8, 10, 60⟩,
  ⟨270, 266, 8, 10, 64⟩,
  ⟨271, 1, 8, 6, 46⟩,
  ⟨271, 2, 8, 8, 46⟩,
  ⟨271, 4, 8, 8, 46⟩,
  ⟨271, 5, 8, 8, 72⟩,
  ⟨271, 8, 8, 6, 46⟩,
  ⟨271, 9, 8, 8, 72⟩,
  ⟨271, 10, 8, 8, 72⟩,
  ⟨271, 256, 8, 8, 46⟩,
  ⟨271, 257, 8, 8, 72⟩,
  ⟨271, 258, 8, 10, 72⟩,
  ⟨271, 260, 8, 10, 72⟩,
  ⟨271, 261, 6, 10, 84⟩,
  ⟨271, 264, 8, 8, 72⟩,
  ⟨271, 265, 8, 10, 84⟩,
  ⟨271, 266, 6, 10, 84⟩,
  ⟨272, 16, 10, 10, 26⟩,
  ⟨272, 256, 10, 12, 22⟩,
  ⟨272, 272, 0, 12, 24⟩,
  ⟨273, 1, 10, 10, 32⟩,
  ⟨273, 16, 10, 10, 32⟩,
  ⟨273, 256, 10, 10, 32⟩,
  ⟨273, 257, 8, 12, 44⟩,
  ⟨273, 272, 8, 12, 44⟩,
  ⟨274, 2, 10, 8, 34⟩,
  ⟨274, 16, 10, 8, 34⟩,
  ⟨274, 18, 10, 10, 44⟩,
  ⟨274, 256, 8, 12, 32⟩,
  ⟨274, 258, 8, 12, 42⟩,
  ⟨274, 272, 8, 12, 42⟩,
  ⟨274, 274, 0, 12, 36⟩,
  ⟨275, 1, 10, 10, 40⟩,
  ⟨275, 2, 10, 8, 40⟩,
  ⟨275, 16, 10, 8, 40⟩,
  ⟨275, 18, 8, 10, 60⟩,
  ⟨275, 256, 10, 10, 40⟩,
  ⟨275, 257, 8, 10, 60⟩,
  ⟨275, 258, 8, 10, 60⟩,
  ⟨275, 272, 8, 10, 60⟩,
  ⟨275, 274, 8, 10, 64⟩,
  ⟨276, 4, 10, 8, 34⟩,
  ⟨276, 16, 10, 8, 34⟩,
  ⟨276, 20, 10, 10, 44⟩,
  ⟨276, 256, 8, 12, 32⟩,
  ⟨276, 260, 8, 12, 42⟩,
  ⟨276, 272, 8, 12, 42⟩,
  ⟨276, 276, 0, 12, 36⟩,
  ⟨277, 1, 10, 8, 42⟩,
  ⟨277, 4, 10, 6, 40⟩,
  ⟨277, 5, 10, 8, 62⟩,
  ⟨277, 16, 10, 8, 42⟩,
  ⟨277, 20, 10, 8, 62⟩,
  ⟨277, 256, 8, 10, 40⟩,
  ⟨277, 257, 8, 10, 58⟩,
  ⟨277, 260, 8, 10, 58⟩,
  ⟨277, 261, 8, 10, 62⟩,
  ⟨277, 272, 8, 10, 58⟩,
  ⟨277, 276, 8, 10, 62⟩,
  ⟨278, 2, 10, 8, 42⟩,
  ⟨278, 4, 10, 8, 42⟩,
  ⟨278, 16, 10, 6, 40⟩,
  ⟨278, 18, 10, 8, 62⟩,
  ⟨278, 20, 10, 8, 62⟩,
  ⟨278, 256, 8, 10, 40⟩,
  ⟨278, 258, 8, 10, 58⟩,
  ⟨278, 260, 8, 10, 58⟩,
  ⟨278, 272, 8, 10, 58⟩,
  ⟨278, 274, 8, 10, 62⟩,
  ⟨278, 276, 8, 10, 62⟩]

theorem erdos1011PriceS9A6L5EdgeRange270Keys : erdos1011PriceS9A6L5EdgeRange270Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange270Domain 270 9 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange270Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange270Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange270 {R J : Nat}
    (hR : 270 ≤ R ∧ R < 279) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange270Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange270Keys erdos1011PriceS9A6L5EdgeRange270Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange270
