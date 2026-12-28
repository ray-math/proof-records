import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range383Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range383Table : List Erdos1011PriceWitness := [
  ⟨383, 1, 3, 3, 30⟩,
  ⟨383, 2, 3, 3, 30⟩,
  ⟨383, 4, 3, 3, 30⟩,
  ⟨383, 5, 3, 5, 51⟩,
  ⟨383, 8, 3, 3, 30⟩,
  ⟨383, 9, 3, 4, 51⟩,
  ⟨383, 10, 3, 4, 51⟩,
  ⟨383, 16, 3, 3, 30⟩,
  ⟨383, 17, 3, 4, 51⟩,
  ⟨383, 18, 3, 4, 50⟩,
  ⟨383, 20, 3, 4, 51⟩,
  ⟨383, 21, 2, 6, 64⟩,
  ⟨383, 32, 3, 3, 30⟩,
  ⟨383, 33, 2, 6, 50⟩,
  ⟨383, 34, 3, 4, 51⟩,
  ⟨383, 36, 3, 4, 51⟩,
  ⟨383, 37, 2, 6, 60⟩,
  ⟨383, 40, 3, 5, 51⟩,
  ⟨383, 41, 2, 6, 60⟩,
  ⟨383, 42, 2, 6, 64⟩,
  ⟨383, 64, 3, 1, 29⟩,
  ⟨383, 65, 3, 3, 49⟩,
  ⟨383, 66, 3, 3, 49⟩,
  ⟨383, 68, 3, 3, 49⟩,
  ⟨383, 69, 2, 6, 66⟩,
  ⟨383, 72, 3, 3, 49⟩,
  ⟨383, 73, 2, 4, 64⟩,
  ⟨383, 74, 3, 5, 66⟩,
  ⟨383, 80, 3, 3, 49⟩,
  ⟨383, 81, 2, 6, 66⟩,
  ⟨383, 82, 3, 4, 66⟩,
  ⟨383, 84, 3, 5, 66⟩,
  ⟨383, 85, 2, 6, 74⟩,
  ⟨383, 256, 3, 1, 29⟩,
  ⟨383, 258, 3, 3, 49⟩,
  ⟨383, 260, 3, 3, 49⟩,
  ⟨383, 264, 3, 3, 49⟩,
  ⟨383, 266, 3, 5, 66⟩,
  ⟨383, 272, 3, 3, 49⟩,
  ⟨383, 274, 3, 4, 66⟩,
  ⟨383, 276, 3, 5, 66⟩,
  ⟨383, 288, 3, 3, 49⟩,
  ⟨383, 290, 2, 6, 66⟩,
  ⟨383, 292, 2, 4, 64⟩,
  ⟨383, 296, 2, 6, 66⟩,
  ⟨383, 298, 2, 6, 74⟩,
  ⟨383, 320, 3, 3, 49⟩,
  ⟨383, 322, 3, 4, 66⟩,
  ⟨383, 324, 3, 4, 65⟩,
  ⟨383, 328, 3, 4, 65⟩,
  ⟨383, 330, 3, 6, 78⟩,
  ⟨383, 336, 3, 4, 66⟩,
  ⟨383, 338, 3, 6, 78⟩,
  ⟨383, 340, 3, 6, 78⟩,
  ⟨384, 128, 8, 8, 16⟩,
  ⟨384, 256, 8, 8, 16⟩,
  ⟨385, 1, 8, 6, 24⟩,
  ⟨385, 128, 8, 6, 24⟩,
  ⟨385, 129, 8, 8, 32⟩,
  ⟨385, 256, 6, 8, 24⟩,
  ⟨386, 2, 8, 6, 22⟩,
  ⟨386, 128, 6, 8, 22⟩,
  ⟨386, 130, 6, 8, 30⟩,
  ⟨386, 256, 8, 6, 24⟩,
  ⟨386, 258, 8, 8, 32⟩,
  ⟨387, 1, 6, 6, 28⟩,
  ⟨387, 2, 6, 6, 28⟩,
  ⟨387, 128, 6, 6, 28⟩,
  ⟨387, 129, 6, 8, 42⟩,
  ⟨387, 130, 6, 6, 42⟩,
  ⟨387, 256, 6, 6, 28⟩,
  ⟨387, 258, 6, 8, 42⟩,
  ⟨388, 4, 8, 6, 24⟩,
  ⟨388, 128, 8, 8, 24⟩,
  ⟨388, 132, 8, 8, 32⟩,
  ⟨388, 256, 8, 8, 24⟩,
  ⟨388, 260, 6, 8, 32⟩]

theorem erdos1011PriceS9A4L9Range383Keys : erdos1011PriceS9A4L9Range383Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range383Domain 383 6 := by decide +kernel

theorem erdos1011PriceS9A4L9Range383Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range383Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range383 {R J : Nat}
    (hR : 383 ≤ R ∧ R < 389) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range383Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range383Keys erdos1011PriceS9A4L9Range383Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range383
