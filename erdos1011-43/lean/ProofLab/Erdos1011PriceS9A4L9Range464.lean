import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range464Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range464Table : List Erdos1011PriceWitness := [
  ⟨464, 16, 8, 4, 30⟩,
  ⟨464, 64, 8, 6, 30⟩,
  ⟨464, 80, 6, 6, 46⟩,
  ⟨464, 128, 6, 8, 28⟩,
  ⟨464, 144, 6, 8, 42⟩,
  ⟨464, 256, 6, 6, 32⟩,
  ⟨464, 272, 6, 6, 44⟩,
  ⟨464, 320, 6, 6, 46⟩,
  ⟨464, 336, 6, 8, 48⟩,
  ⟨465, 1, 6, 6, 34⟩,
  ⟨465, 16, 6, 4, 32⟩,
  ⟨465, 17, 6, 6, 52⟩,
  ⟨465, 64, 6, 4, 34⟩,
  ⟨465, 65, 6, 6, 52⟩,
  ⟨465, 80, 6, 6, 52⟩,
  ⟨465, 81, 6, 6, 60⟩,
  ⟨465, 128, 6, 6, 34⟩,
  ⟨465, 129, 4, 8, 54⟩,
  ⟨465, 144, 6, 6, 52⟩,
  ⟨465, 145, 4, 8, 62⟩,
  ⟨465, 256, 6, 6, 34⟩,
  ⟨465, 272, 6, 6, 52⟩,
  ⟨465, 320, 6, 6, 54⟩,
  ⟨465, 336, 6, 8, 62⟩,
  ⟨466, 2, 6, 4, 34⟩,
  ⟨466, 16, 6, 4, 34⟩,
  ⟨466, 18, 6, 4, 52⟩,
  ⟨466, 64, 6, 6, 34⟩,
  ⟨466, 66, 6, 6, 52⟩,
  ⟨466, 80, 6, 6, 54⟩,
  ⟨466, 82, 6, 6, 60⟩,
  ⟨466, 128, 6, 8, 32⟩,
  ⟨466, 130, 4, 8, 50⟩,
  ⟨466, 144, 4, 8, 50⟩,
  ⟨466, 146, 4, 8, 56⟩,
  ⟨466, 256, 6, 6, 34⟩,
  ⟨466, 258, 6, 6, 54⟩,
  ⟨466, 272, 6, 6, 52⟩,
  ⟨466, 274, 6, 6, 60⟩,
  ⟨466, 320, 6, 6, 52⟩,
  ⟨466, 322, 6, 6, 62⟩,
  ⟨466, 336, 6, 6, 62⟩,
  ⟨466, 338, 6, 8, 60⟩,
  ⟨467, 1, 4, 6, 36⟩,
  ⟨467, 2, 6, 4, 36⟩,
  ⟨467, 16, 6, 2, 34⟩,
  ⟨467, 17, 4, 6, 54⟩,
  ⟨467, 18, 4, 4, 54⟩,
  ⟨467, 64, 6, 4, 34⟩,
  ⟨467, 65, 4, 6, 54⟩,
  ⟨467, 66, 4, 4, 56⟩,
  ⟨467, 80, 4, 4, 56⟩,
  ⟨467, 81, 4, 6, 66⟩,
  ⟨467, 82, 4, 6, 66⟩,
  ⟨467, 128, 4, 6, 36⟩,
  ⟨467, 129, 4, 6, 54⟩,
  ⟨467, 130, 4, 6, 54⟩,
  ⟨467, 144, 4, 6, 54⟩,
  ⟨467, 145, 4, 6, 66⟩,
  ⟨467, 146, 4, 6, 64⟩,
  ⟨467, 256, 4, 6, 36⟩,
  ⟨467, 258, 4, 6, 54⟩,
  ⟨467, 272, 4, 6, 54⟩,
  ⟨467, 274, 4, 6, 64⟩,
  ⟨467, 320, 4, 6, 54⟩,
  ⟨467, 322, 4, 6, 66⟩,
  ⟨467, 336, 4, 6, 66⟩,
  ⟨467, 338, 4, 6, 72⟩]

theorem erdos1011PriceS9A4L9Range464Keys : erdos1011PriceS9A4L9Range464Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range464Domain 464 4 := by decide +kernel

theorem erdos1011PriceS9A4L9Range464Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range464Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range464 {R J : Nat}
    (hR : 464 ≤ R ∧ R < 468) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range464Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range464Keys erdos1011PriceS9A4L9Range464Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range464
