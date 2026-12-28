import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range330Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range330Table : List Erdos1011PriceWitness := [
  ⟨330, 2, 6, 6, 28⟩,
  ⟨330, 8, 6, 6, 28⟩,
  ⟨330, 10, 6, 6, 42⟩,
  ⟨330, 64, 6, 6, 28⟩,
  ⟨330, 66, 6, 6, 40⟩,
  ⟨330, 72, 4, 6, 40⟩,
  ⟨330, 74, 4, 6, 40⟩,
  ⟨330, 256, 6, 6, 28⟩,
  ⟨330, 258, 6, 6, 40⟩,
  ⟨330, 264, 6, 6, 40⟩,
  ⟨330, 266, 6, 6, 44⟩,
  ⟨330, 320, 6, 6, 42⟩,
  ⟨330, 322, 6, 6, 44⟩,
  ⟨330, 328, 4, 6, 40⟩,
  ⟨330, 330, 0, 8, 32⟩,
  ⟨331, 1, 6, 8, 32⟩,
  ⟨331, 2, 6, 6, 34⟩,
  ⟨331, 8, 6, 4, 34⟩,
  ⟨331, 9, 4, 8, 50⟩,
  ⟨331, 10, 6, 6, 54⟩,
  ⟨331, 64, 6, 4, 34⟩,
  ⟨331, 65, 4, 8, 50⟩,
  ⟨331, 66, 6, 6, 52⟩,
  ⟨331, 72, 6, 4, 52⟩,
  ⟨331, 73, 4, 8, 56⟩,
  ⟨331, 74, 6, 6, 60⟩,
  ⟨331, 256, 6, 6, 34⟩,
  ⟨331, 258, 6, 6, 52⟩,
  ⟨331, 264, 6, 6, 52⟩,
  ⟨331, 266, 6, 6, 62⟩,
  ⟨331, 320, 6, 6, 54⟩,
  ⟨331, 322, 6, 6, 62⟩,
  ⟨331, 328, 6, 6, 60⟩,
  ⟨331, 330, 6, 8, 60⟩,
  ⟨332, 4, 6, 8, 30⟩,
  ⟨332, 8, 6, 8, 30⟩,
  ⟨332, 64, 8, 6, 30⟩,
  ⟨332, 68, 6, 8, 44⟩,
  ⟨332, 72, 6, 6, 44⟩,
  ⟨332, 256, 8, 6, 30⟩,
  ⟨332, 260, 6, 6, 44⟩,
  ⟨332, 264, 6, 8, 44⟩,
  ⟨332, 320, 6, 6, 46⟩,
  ⟨332, 324, 6, 8, 46⟩,
  ⟨332, 328, 6, 8, 46⟩,
  ⟨333, 1, 6, 6, 32⟩,
  ⟨333, 4, 6, 6, 32⟩,
  ⟨333, 5, 6, 6, 54⟩,
  ⟨333, 8, 6, 6, 32⟩,
  ⟨333, 9, 4, 6, 50⟩,
  ⟨333, 64, 6, 4, 32⟩,
  ⟨333, 65, 6, 6, 50⟩,
  ⟨333, 68, 6, 6, 50⟩,
  ⟨333, 69, 4, 6, 62⟩,
  ⟨333, 72, 4, 6, 50⟩,
  ⟨333, 73, 4, 6, 54⟩,
  ⟨333, 256, 6, 6, 32⟩,
  ⟨333, 260, 6, 6, 50⟩,
  ⟨333, 264, 4, 6, 50⟩,
  ⟨333, 320, 6, 6, 52⟩,
  ⟨333, 324, 4, 6, 60⟩,
  ⟨333, 328, 4, 8, 56⟩]

theorem erdos1011PriceS9A4L9Range330Keys : erdos1011PriceS9A4L9Range330Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range330Domain 330 4 := by decide +kernel

theorem erdos1011PriceS9A4L9Range330Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range330Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range330 {R J : Nat}
    (hR : 330 ≤ R ∧ R < 334) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range330Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range330Keys erdos1011PriceS9A4L9Range330Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range330
