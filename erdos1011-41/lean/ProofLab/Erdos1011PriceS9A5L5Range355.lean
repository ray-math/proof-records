import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range355Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range355Table : List Erdos1011PriceWitness := [
  ⟨355, 1, 6, 6, 36⟩,
  ⟨355, 2, 6, 6, 36⟩,
  ⟨355, 32, 6, 6, 36⟩,
  ⟨355, 33, 6, 8, 56⟩,
  ⟨355, 34, 6, 8, 56⟩,
  ⟨355, 64, 6, 6, 36⟩,
  ⟨355, 65, 6, 8, 56⟩,
  ⟨355, 66, 6, 8, 56⟩,
  ⟨355, 96, 6, 8, 56⟩,
  ⟨355, 97, 6, 8, 68⟩,
  ⟨355, 98, 6, 8, 68⟩,
  ⟨355, 256, 6, 6, 36⟩,
  ⟨355, 257, 6, 8, 56⟩,
  ⟨355, 258, 6, 8, 56⟩,
  ⟨355, 288, 6, 8, 56⟩,
  ⟨355, 289, 6, 8, 68⟩,
  ⟨355, 290, 6, 8, 68⟩,
  ⟨355, 320, 6, 8, 56⟩,
  ⟨355, 321, 6, 8, 68⟩,
  ⟨355, 322, 6, 8, 68⟩,
  ⟨355, 352, 4, 10, 62⟩,
  ⟨355, 353, 4, 10, 60⟩,
  ⟨355, 354, 4, 10, 60⟩,
  ⟨356, 4, 8, 6, 30⟩,
  ⟨356, 32, 8, 8, 32⟩,
  ⟨356, 36, 8, 8, 48⟩,
  ⟨356, 64, 8, 8, 32⟩,
  ⟨356, 68, 8, 8, 48⟩,
  ⟨356, 96, 6, 10, 50⟩,
  ⟨356, 100, 6, 10, 54⟩,
  ⟨356, 256, 8, 8, 32⟩,
  ⟨356, 260, 8, 8, 48⟩,
  ⟨356, 288, 6, 10, 50⟩,
  ⟨356, 292, 6, 10, 54⟩,
  ⟨356, 320, 6, 10, 50⟩,
  ⟨356, 324, 6, 10, 54⟩,
  ⟨356, 352, 4, 10, 46⟩,
  ⟨356, 356, 0, 10, 40⟩,
  ⟨357, 1, 8, 4, 38⟩,
  ⟨357, 4, 8, 4, 38⟩,
  ⟨357, 5, 6, 6, 60⟩,
  ⟨357, 32, 6, 8, 40⟩,
  ⟨357, 33, 6, 8, 60⟩,
  ⟨357, 36, 6, 8, 60⟩,
  ⟨357, 37, 6, 8, 68⟩,
  ⟨357, 64, 6, 8, 40⟩,
  ⟨357, 65, 6, 8, 60⟩,
  ⟨357, 68, 6, 8, 60⟩,
  ⟨357, 69, 6, 8, 68⟩,
  ⟨357, 96, 6, 8, 60⟩,
  ⟨357, 97, 6, 8, 70⟩,
  ⟨357, 100, 6, 8, 70⟩,
  ⟨357, 101, 6, 10, 68⟩,
  ⟨357, 256, 6, 8, 40⟩,
  ⟨357, 257, 6, 8, 60⟩,
  ⟨357, 260, 6, 8, 60⟩,
  ⟨357, 261, 6, 8, 68⟩,
  ⟨357, 288, 6, 8, 60⟩,
  ⟨357, 289, 6, 8, 70⟩,
  ⟨357, 292, 6, 8, 70⟩,
  ⟨357, 293, 6, 10, 68⟩,
  ⟨357, 320, 6, 8, 60⟩,
  ⟨357, 321, 6, 8, 70⟩,
  ⟨357, 324, 6, 8, 70⟩,
  ⟨357, 325, 6, 10, 68⟩,
  ⟨357, 352, 3, 10, 58⟩,
  ⟨357, 353, 0, 10, 56⟩,
  ⟨357, 356, 0, 10, 56⟩,
  ⟨357, 357, 0, 10, 50⟩]

theorem erdos1011PriceS9A5L5Range355Keys : erdos1011PriceS9A5L5Range355Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range355Domain 355 3 := by decide +kernel

theorem erdos1011PriceS9A5L5Range355Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range355Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range355 {R J : Nat}
    (hR : 355 ≤ R ∧ R < 358) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range355Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range355Keys erdos1011PriceS9A5L5Range355Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range355
