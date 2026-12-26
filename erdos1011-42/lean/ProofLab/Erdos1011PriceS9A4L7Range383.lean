import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range383Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range383Table : List Erdos1011PriceWitness := [
  ⟨383, 1, 3, 3, 32⟩,
  ⟨383, 2, 3, 3, 32⟩,
  ⟨383, 4, 3, 3, 32⟩,
  ⟨383, 5, 3, 5, 53⟩,
  ⟨383, 8, 3, 3, 32⟩,
  ⟨383, 9, 3, 5, 53⟩,
  ⟨383, 10, 3, 5, 53⟩,
  ⟨383, 16, 3, 3, 32⟩,
  ⟨383, 17, 3, 5, 53⟩,
  ⟨383, 18, 3, 5, 53⟩,
  ⟨383, 20, 3, 5, 53⟩,
  ⟨383, 21, 3, 6, 70⟩,
  ⟨383, 32, 3, 3, 32⟩,
  ⟨383, 33, 3, 5, 53⟩,
  ⟨383, 34, 3, 5, 53⟩,
  ⟨383, 36, 3, 5, 53⟩,
  ⟨383, 37, 3, 6, 70⟩,
  ⟨383, 40, 3, 5, 53⟩,
  ⟨383, 41, 3, 6, 70⟩,
  ⟨383, 42, 3, 6, 70⟩,
  ⟨383, 64, 3, 3, 32⟩,
  ⟨383, 66, 3, 5, 53⟩,
  ⟨383, 68, 3, 5, 53⟩,
  ⟨383, 72, 3, 5, 53⟩,
  ⟨383, 74, 3, 6, 70⟩,
  ⟨383, 80, 3, 5, 53⟩,
  ⟨383, 82, 3, 6, 70⟩,
  ⟨383, 84, 3, 6, 70⟩,
  ⟨383, 256, 3, 3, 32⟩,
  ⟨383, 257, 3, 5, 53⟩,
  ⟨383, 258, 3, 5, 53⟩,
  ⟨383, 260, 3, 5, 53⟩,
  ⟨383, 261, 3, 6, 70⟩,
  ⟨383, 264, 3, 5, 53⟩,
  ⟨383, 265, 3, 6, 70⟩,
  ⟨383, 266, 3, 6, 70⟩,
  ⟨383, 272, 3, 5, 53⟩,
  ⟨383, 273, 3, 6, 70⟩,
  ⟨383, 274, 3, 6, 70⟩,
  ⟨383, 276, 3, 6, 70⟩,
  ⟨383, 277, 3, 8, 84⟩,
  ⟨383, 288, 3, 5, 53⟩,
  ⟨383, 289, 3, 6, 70⟩,
  ⟨383, 290, 3, 6, 70⟩,
  ⟨383, 292, 3, 6, 70⟩,
  ⟨383, 293, 3, 8, 84⟩,
  ⟨383, 296, 3, 6, 70⟩,
  ⟨383, 297, 3, 8, 84⟩,
  ⟨383, 298, 3, 8, 84⟩,
  ⟨383, 320, 3, 5, 53⟩,
  ⟨383, 322, 3, 6, 70⟩,
  ⟨383, 324, 3, 6, 70⟩,
  ⟨383, 328, 3, 6, 70⟩,
  ⟨383, 330, 3, 8, 84⟩,
  ⟨383, 336, 3, 6, 70⟩,
  ⟨383, 338, 3, 8, 84⟩,
  ⟨383, 340, 3, 8, 84⟩,
  ⟨384, 128, 8, 8, 16⟩,
  ⟨384, 256, 8, 8, 16⟩,
  ⟨384, 384, 0, 8, 16⟩,
  ⟨385, 1, 8, 6, 22⟩,
  ⟨385, 128, 8, 8, 24⟩,
  ⟨385, 129, 8, 8, 32⟩,
  ⟨385, 256, 8, 8, 24⟩,
  ⟨385, 257, 8, 8, 32⟩,
  ⟨385, 384, 6, 8, 28⟩,
  ⟨385, 385, 0, 8, 24⟩,
  ⟨386, 2, 8, 6, 22⟩,
  ⟨386, 128, 8, 8, 24⟩,
  ⟨386, 130, 8, 8, 32⟩,
  ⟨386, 256, 8, 8, 24⟩,
  ⟨386, 258, 8, 8, 32⟩,
  ⟨386, 384, 6, 8, 28⟩,
  ⟨386, 386, 0, 8, 24⟩]

theorem erdos1011PriceS9A4L7Range383Keys : erdos1011PriceS9A4L7Range383Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range383Domain 383 4 := by decide +kernel

theorem erdos1011PriceS9A4L7Range383Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range383Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range383 {R J : Nat}
    (hR : 383 ≤ R ∧ R < 387) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range383Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range383Keys erdos1011PriceS9A4L7Range383Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range383
