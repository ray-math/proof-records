import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange271Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange271Table : List Erdos1011PriceWitness := [
  ⟨271, 1, 8, 8, 46⟩,
  ⟨271, 2, 8, 8, 46⟩,
  ⟨271, 4, 8, 8, 46⟩,
  ⟨271, 5, 8, 10, 72⟩,
  ⟨271, 8, 8, 8, 46⟩,
  ⟨271, 9, 8, 8, 72⟩,
  ⟨271, 10, 8, 10, 72⟩,
  ⟨271, 256, 8, 8, 46⟩,
  ⟨271, 257, 8, 10, 72⟩,
  ⟨271, 258, 8, 10, 72⟩,
  ⟨271, 260, 8, 10, 72⟩,
  ⟨271, 261, 8, 10, 86⟩,
  ⟨271, 264, 8, 10, 72⟩,
  ⟨271, 265, 8, 10, 84⟩,
  ⟨271, 266, 8, 10, 86⟩,
  ⟨272, 16, 10, 10, 28⟩,
  ⟨272, 256, 10, 12, 22⟩,
  ⟨272, 272, 0, 12, 24⟩,
  ⟨273, 1, 10, 10, 34⟩,
  ⟨273, 16, 10, 10, 34⟩,
  ⟨273, 17, 10, 10, 44⟩,
  ⟨273, 256, 10, 12, 32⟩,
  ⟨273, 257, 8, 12, 44⟩,
  ⟨273, 272, 8, 12, 44⟩,
  ⟨273, 273, 0, 12, 36⟩,
  ⟨274, 2, 10, 10, 34⟩,
  ⟨274, 16, 10, 10, 34⟩,
  ⟨274, 18, 10, 10, 44⟩,
  ⟨274, 256, 10, 12, 32⟩,
  ⟨274, 258, 8, 12, 44⟩,
  ⟨274, 272, 8, 12, 44⟩,
  ⟨274, 274, 0, 12, 36⟩,
  ⟨275, 1, 10, 10, 40⟩,
  ⟨275, 2, 10, 10, 40⟩,
  ⟨275, 16, 10, 8, 40⟩,
  ⟨275, 17, 10, 10, 60⟩,
  ⟨275, 18, 10, 10, 60⟩,
  ⟨275, 256, 10, 10, 40⟩,
  ⟨275, 257, 8, 10, 62⟩,
  ⟨275, 258, 8, 10, 62⟩,
  ⟨275, 272, 8, 10, 62⟩,
  ⟨275, 273, 8, 12, 64⟩,
  ⟨275, 274, 8, 12, 64⟩,
  ⟨276, 4, 10, 8, 36⟩,
  ⟨276, 16, 10, 8, 36⟩,
  ⟨276, 20, 10, 10, 46⟩,
  ⟨276, 256, 8, 12, 32⟩,
  ⟨276, 260, 8, 12, 42⟩,
  ⟨276, 272, 8, 12, 42⟩,
  ⟨276, 276, 0, 12, 36⟩,
  ⟨277, 1, 10, 8, 44⟩,
  ⟨277, 4, 10, 8, 42⟩,
  ⟨277, 5, 10, 8, 64⟩,
  ⟨277, 16, 10, 8, 44⟩,
  ⟨277, 17, 10, 8, 64⟩,
  ⟨277, 20, 10, 8, 64⟩,
  ⟨277, 21, 10, 10, 64⟩,
  ⟨277, 256, 8, 12, 40⟩,
  ⟨277, 257, 8, 12, 58⟩,
  ⟨277, 260, 8, 10, 60⟩,
  ⟨277, 261, 8, 12, 62⟩,
  ⟨277, 272, 8, 12, 58⟩,
  ⟨277, 273, 6, 12, 58⟩,
  ⟨277, 276, 8, 12, 62⟩,
  ⟨277, 277, 0, 12, 48⟩,
  ⟨278, 2, 10, 10, 42⟩,
  ⟨278, 4, 10, 8, 42⟩,
  ⟨278, 16, 10, 8, 40⟩,
  ⟨278, 18, 10, 10, 62⟩,
  ⟨278, 20, 10, 10, 62⟩,
  ⟨278, 256, 8, 10, 42⟩,
  ⟨278, 258, 8, 12, 58⟩,
  ⟨278, 260, 8, 10, 60⟩,
  ⟨278, 272, 8, 10, 60⟩,
  ⟨278, 274, 8, 12, 62⟩,
  ⟨278, 276, 8, 12, 64⟩]

theorem erdos1011PriceS10A6L7EdgeRange271Keys : erdos1011PriceS10A6L7EdgeRange271Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange271Domain 271 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange271Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange271Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange271 {R J : Nat}
    (hR : 271 ≤ R ∧ R < 279) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange271Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange271Keys erdos1011PriceS10A6L7EdgeRange271Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange271
