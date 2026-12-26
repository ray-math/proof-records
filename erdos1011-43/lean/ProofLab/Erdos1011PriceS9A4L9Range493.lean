import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range493Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range493Table : List Erdos1011PriceWitness := [
  ⟨493, 1, 4, 2, 34⟩,
  ⟨493, 4, 4, 2, 34⟩,
  ⟨493, 5, 4, 4, 56⟩,
  ⟨493, 8, 4, 2, 34⟩,
  ⟨493, 9, 4, 4, 54⟩,
  ⟨493, 32, 4, 2, 34⟩,
  ⟨493, 33, 4, 4, 54⟩,
  ⟨493, 36, 4, 4, 54⟩,
  ⟨493, 37, 4, 4, 70⟩,
  ⟨493, 40, 4, 4, 56⟩,
  ⟨493, 41, 4, 4, 70⟩,
  ⟨493, 64, 4, 4, 34⟩,
  ⟨493, 65, 3, 5, 55⟩,
  ⟨493, 68, 3, 5, 55⟩,
  ⟨493, 69, 3, 6, 68⟩,
  ⟨493, 72, 3, 5, 55⟩,
  ⟨493, 73, 3, 6, 66⟩,
  ⟨493, 128, 4, 4, 34⟩,
  ⟨493, 129, 4, 4, 56⟩,
  ⟨493, 132, 4, 4, 56⟩,
  ⟨493, 133, 3, 6, 70⟩,
  ⟨493, 136, 4, 4, 56⟩,
  ⟨493, 137, 3, 6, 68⟩,
  ⟨493, 160, 4, 4, 56⟩,
  ⟨493, 161, 3, 6, 68⟩,
  ⟨493, 164, 3, 6, 68⟩,
  ⟨493, 165, 3, 6, 77⟩,
  ⟨493, 168, 3, 6, 70⟩,
  ⟨493, 169, 3, 6, 77⟩,
  ⟨493, 256, 4, 4, 34⟩,
  ⟨493, 260, 3, 5, 55⟩,
  ⟨493, 264, 3, 5, 55⟩,
  ⟨493, 288, 3, 5, 55⟩,
  ⟨493, 292, 3, 6, 66⟩,
  ⟨493, 296, 3, 6, 68⟩,
  ⟨493, 320, 3, 6, 53⟩,
  ⟨493, 324, 3, 6, 66⟩,
  ⟨493, 328, 3, 6, 66⟩,
  ⟨494, 2, 4, 2, 34⟩,
  ⟨494, 4, 4, 4, 34⟩,
  ⟨494, 8, 4, 2, 34⟩,
  ⟨494, 10, 4, 4, 54⟩,
  ⟨494, 32, 4, 2, 34⟩,
  ⟨494, 34, 4, 4, 54⟩,
  ⟨494, 36, 3, 5, 55⟩,
  ⟨494, 40, 4, 4, 56⟩,
  ⟨494, 42, 4, 4, 70⟩,
  ⟨494, 64, 4, 4, 34⟩,
  ⟨494, 66, 4, 4, 56⟩,
  ⟨494, 68, 3, 6, 53⟩,
  ⟨494, 72, 4, 4, 56⟩,
  ⟨494, 74, 3, 6, 68⟩,
  ⟨494, 128, 4, 4, 34⟩,
  ⟨494, 130, 4, 4, 56⟩,
  ⟨494, 132, 3, 6, 53⟩,
  ⟨494, 136, 4, 4, 56⟩,
  ⟨494, 138, 3, 6, 68⟩,
  ⟨494, 160, 4, 4, 56⟩,
  ⟨494, 162, 3, 6, 68⟩,
  ⟨494, 164, 3, 6, 66⟩,
  ⟨494, 168, 3, 6, 70⟩,
  ⟨494, 170, 3, 6, 77⟩,
  ⟨494, 256, 4, 2, 34⟩,
  ⟨494, 258, 4, 4, 56⟩,
  ⟨494, 260, 3, 5, 55⟩,
  ⟨494, 264, 4, 4, 54⟩,
  ⟨494, 266, 4, 4, 70⟩,
  ⟨494, 288, 4, 4, 54⟩,
  ⟨494, 290, 4, 4, 70⟩,
  ⟨494, 292, 3, 6, 66⟩,
  ⟨494, 296, 4, 4, 70⟩,
  ⟨494, 298, 4, 6, 80⟩,
  ⟨494, 320, 4, 4, 56⟩,
  ⟨494, 322, 3, 6, 70⟩,
  ⟨494, 324, 3, 6, 66⟩,
  ⟨494, 328, 3, 6, 68⟩,
  ⟨494, 330, 3, 6, 77⟩]

theorem erdos1011PriceS9A4L9Range493Keys : erdos1011PriceS9A4L9Range493Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range493Domain 493 2 := by decide +kernel

theorem erdos1011PriceS9A4L9Range493Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range493Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range493 {R J : Nat}
    (hR : 493 ≤ R ∧ R < 495) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range493Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range493Keys erdos1011PriceS9A4L9Range493Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range493
