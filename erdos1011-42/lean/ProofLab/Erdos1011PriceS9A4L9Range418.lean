import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range418Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range418Table : List Erdos1011PriceWitness := [
  ⟨418, 2, 6, 6, 28⟩,
  ⟨418, 32, 6, 6, 28⟩,
  ⟨418, 34, 6, 6, 40⟩,
  ⟨418, 128, 6, 6, 28⟩,
  ⟨418, 130, 6, 6, 40⟩,
  ⟨418, 160, 6, 8, 42⟩,
  ⟨418, 162, 6, 8, 44⟩,
  ⟨418, 256, 6, 6, 28⟩,
  ⟨418, 258, 6, 8, 42⟩,
  ⟨418, 288, 6, 6, 40⟩,
  ⟨418, 290, 6, 8, 44⟩,
  ⟨419, 1, 6, 6, 34⟩,
  ⟨419, 2, 6, 6, 34⟩,
  ⟨419, 32, 6, 4, 32⟩,
  ⟨419, 33, 6, 6, 52⟩,
  ⟨419, 34, 6, 6, 52⟩,
  ⟨419, 128, 6, 4, 34⟩,
  ⟨419, 129, 6, 6, 54⟩,
  ⟨419, 130, 6, 6, 52⟩,
  ⟨419, 160, 6, 6, 52⟩,
  ⟨419, 161, 6, 8, 62⟩,
  ⟨419, 162, 6, 6, 60⟩,
  ⟨419, 256, 6, 6, 34⟩,
  ⟨419, 258, 4, 8, 54⟩,
  ⟨419, 288, 6, 6, 52⟩,
  ⟨419, 290, 4, 8, 62⟩,
  ⟨420, 4, 6, 6, 30⟩,
  ⟨420, 32, 6, 6, 30⟩,
  ⟨420, 36, 6, 6, 42⟩,
  ⟨420, 128, 6, 6, 30⟩,
  ⟨420, 132, 6, 6, 44⟩,
  ⟨420, 160, 6, 6, 46⟩,
  ⟨420, 164, 6, 8, 46⟩,
  ⟨420, 256, 6, 8, 28⟩,
  ⟨420, 260, 6, 8, 40⟩,
  ⟨420, 288, 6, 8, 42⟩,
  ⟨420, 292, 6, 8, 42⟩,
  ⟨421, 1, 6, 6, 34⟩,
  ⟨421, 4, 6, 4, 34⟩,
  ⟨421, 5, 6, 6, 54⟩,
  ⟨421, 32, 6, 4, 34⟩,
  ⟨421, 33, 6, 6, 52⟩,
  ⟨421, 36, 6, 4, 52⟩,
  ⟨421, 37, 6, 6, 60⟩,
  ⟨421, 128, 6, 6, 34⟩,
  ⟨421, 129, 6, 6, 52⟩,
  ⟨421, 132, 6, 6, 52⟩,
  ⟨421, 133, 6, 6, 62⟩,
  ⟨421, 160, 6, 6, 54⟩,
  ⟨421, 161, 6, 6, 62⟩,
  ⟨421, 164, 6, 6, 60⟩,
  ⟨421, 165, 6, 8, 60⟩,
  ⟨421, 256, 6, 8, 32⟩,
  ⟨421, 260, 4, 8, 50⟩,
  ⟨421, 288, 4, 8, 50⟩,
  ⟨421, 292, 4, 8, 56⟩,
  ⟨422, 2, 6, 6, 32⟩,
  ⟨422, 4, 6, 6, 32⟩,
  ⟨422, 32, 6, 4, 32⟩,
  ⟨422, 34, 6, 6, 50⟩,
  ⟨422, 36, 4, 6, 50⟩,
  ⟨422, 128, 6, 6, 32⟩,
  ⟨422, 130, 6, 6, 50⟩,
  ⟨422, 132, 4, 6, 50⟩,
  ⟨422, 160, 6, 6, 52⟩,
  ⟨422, 162, 4, 6, 60⟩,
  ⟨422, 164, 4, 8, 56⟩,
  ⟨422, 256, 6, 6, 32⟩,
  ⟨422, 258, 6, 6, 54⟩,
  ⟨422, 260, 4, 6, 50⟩,
  ⟨422, 288, 6, 6, 50⟩,
  ⟨422, 290, 4, 6, 62⟩,
  ⟨422, 292, 4, 6, 54⟩]

theorem erdos1011PriceS9A4L9Range418Keys : erdos1011PriceS9A4L9Range418Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range418Domain 418 5 := by decide +kernel

theorem erdos1011PriceS9A4L9Range418Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range418Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range418 {R J : Nat}
    (hR : 418 ≤ R ∧ R < 423) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range418Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range418Keys erdos1011PriceS9A4L9Range418Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range418
