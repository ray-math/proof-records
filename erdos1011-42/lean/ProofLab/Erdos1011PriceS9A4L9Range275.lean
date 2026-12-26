import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range275Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range275Table : List Erdos1011PriceWitness := [
  ⟨275, 1, 6, 8, 28⟩,
  ⟨275, 2, 6, 6, 30⟩,
  ⟨275, 16, 6, 6, 30⟩,
  ⟨275, 17, 6, 8, 42⟩,
  ⟨275, 18, 6, 6, 42⟩,
  ⟨275, 256, 6, 6, 30⟩,
  ⟨275, 258, 6, 8, 44⟩,
  ⟨275, 272, 6, 6, 44⟩,
  ⟨275, 274, 6, 8, 46⟩,
  ⟨276, 4, 6, 6, 24⟩,
  ⟨276, 16, 8, 6, 22⟩,
  ⟨276, 20, 6, 8, 32⟩,
  ⟨276, 256, 6, 8, 22⟩,
  ⟨276, 260, 6, 8, 28⟩,
  ⟨276, 272, 6, 8, 30⟩,
  ⟨276, 276, 0, 8, 24⟩,
  ⟨277, 1, 6, 6, 30⟩,
  ⟨277, 4, 6, 4, 30⟩,
  ⟨277, 5, 6, 6, 44⟩,
  ⟨277, 16, 6, 6, 30⟩,
  ⟨277, 17, 6, 6, 42⟩,
  ⟨277, 20, 6, 6, 42⟩,
  ⟨277, 21, 6, 8, 46⟩,
  ⟨277, 256, 6, 8, 28⟩,
  ⟨277, 260, 6, 6, 42⟩,
  ⟨277, 272, 6, 8, 42⟩,
  ⟨277, 276, 6, 8, 44⟩,
  ⟨278, 2, 6, 6, 28⟩,
  ⟨278, 4, 6, 6, 28⟩,
  ⟨278, 16, 6, 6, 28⟩,
  ⟨278, 18, 6, 6, 40⟩,
  ⟨278, 20, 6, 8, 42⟩,
  ⟨278, 256, 6, 6, 28⟩,
  ⟨278, 258, 6, 8, 42⟩,
  ⟨278, 260, 6, 6, 40⟩,
  ⟨278, 272, 6, 6, 40⟩,
  ⟨278, 274, 6, 8, 44⟩,
  ⟨278, 276, 6, 8, 44⟩,
  ⟨279, 1, 6, 6, 34⟩,
  ⟨279, 2, 6, 6, 34⟩,
  ⟨279, 4, 6, 4, 34⟩,
  ⟨279, 5, 6, 6, 54⟩,
  ⟨279, 16, 6, 4, 32⟩,
  ⟨279, 17, 6, 6, 52⟩,
  ⟨279, 18, 6, 6, 52⟩,
  ⟨279, 20, 6, 6, 52⟩,
  ⟨279, 21, 6, 8, 62⟩,
  ⟨279, 256, 6, 6, 34⟩,
  ⟨279, 258, 4, 8, 54⟩,
  ⟨279, 260, 6, 6, 52⟩,
  ⟨279, 272, 6, 6, 52⟩,
  ⟨279, 274, 4, 8, 62⟩,
  ⟨279, 276, 6, 6, 60⟩,
  ⟨280, 8, 6, 8, 24⟩,
  ⟨280, 16, 6, 8, 24⟩,
  ⟨280, 256, 8, 6, 22⟩,
  ⟨280, 264, 6, 8, 32⟩,
  ⟨280, 272, 6, 8, 32⟩,
  ⟨281, 1, 6, 6, 28⟩,
  ⟨281, 8, 6, 6, 28⟩,
  ⟨281, 9, 6, 8, 40⟩,
  ⟨281, 16, 6, 6, 28⟩,
  ⟨281, 17, 6, 8, 42⟩,
  ⟨281, 256, 6, 6, 28⟩,
  ⟨281, 264, 6, 8, 42⟩,
  ⟨281, 272, 6, 6, 44⟩,
  ⟨282, 2, 6, 4, 30⟩,
  ⟨282, 8, 6, 6, 30⟩,
  ⟨282, 10, 6, 6, 44⟩,
  ⟨282, 16, 6, 8, 28⟩,
  ⟨282, 18, 6, 6, 42⟩,
  ⟨282, 256, 6, 6, 30⟩,
  ⟨282, 258, 6, 6, 42⟩,
  ⟨282, 264, 6, 6, 42⟩,
  ⟨282, 266, 6, 8, 46⟩,
  ⟨282, 272, 6, 8, 42⟩,
  ⟨282, 274, 6, 8, 44⟩]

theorem erdos1011PriceS9A4L9Range275Keys : erdos1011PriceS9A4L9Range275Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range275Domain 275 8 := by decide +kernel

theorem erdos1011PriceS9A4L9Range275Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range275Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range275 {R J : Nat}
    (hR : 275 ≤ R ∧ R < 283) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range275Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range275Keys erdos1011PriceS9A4L9Range275Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range275
