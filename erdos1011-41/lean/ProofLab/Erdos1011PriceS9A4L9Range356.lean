import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range356Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range356Table : List Erdos1011PriceWitness := [
  ⟨356, 4, 6, 6, 30⟩,
  ⟨356, 32, 6, 8, 28⟩,
  ⟨356, 36, 6, 8, 40⟩,
  ⟨356, 64, 6, 6, 30⟩,
  ⟨356, 68, 6, 6, 44⟩,
  ⟨356, 256, 6, 6, 30⟩,
  ⟨356, 260, 6, 6, 42⟩,
  ⟨356, 288, 6, 8, 42⟩,
  ⟨356, 292, 6, 8, 42⟩,
  ⟨356, 320, 6, 6, 46⟩,
  ⟨356, 324, 6, 8, 46⟩,
  ⟨357, 1, 6, 6, 32⟩,
  ⟨357, 4, 6, 4, 32⟩,
  ⟨357, 5, 6, 6, 52⟩,
  ⟨357, 32, 6, 6, 32⟩,
  ⟨357, 33, 4, 6, 50⟩,
  ⟨357, 36, 4, 6, 50⟩,
  ⟨357, 37, 4, 8, 56⟩,
  ⟨357, 64, 6, 6, 32⟩,
  ⟨357, 65, 6, 6, 50⟩,
  ⟨357, 68, 6, 6, 50⟩,
  ⟨357, 69, 4, 6, 60⟩,
  ⟨357, 256, 6, 6, 32⟩,
  ⟨357, 260, 6, 6, 50⟩,
  ⟨357, 288, 4, 6, 50⟩,
  ⟨357, 292, 4, 6, 54⟩,
  ⟨357, 320, 6, 6, 54⟩,
  ⟨357, 324, 4, 6, 62⟩,
  ⟨358, 2, 6, 6, 34⟩,
  ⟨358, 4, 6, 6, 34⟩,
  ⟨358, 32, 6, 6, 34⟩,
  ⟨358, 34, 4, 6, 54⟩,
  ⟨358, 36, 4, 8, 48⟩,
  ⟨358, 64, 6, 6, 34⟩,
  ⟨358, 66, 6, 6, 52⟩,
  ⟨358, 68, 4, 6, 54⟩,
  ⟨358, 256, 6, 4, 32⟩,
  ⟨358, 258, 6, 6, 52⟩,
  ⟨358, 260, 6, 6, 52⟩,
  ⟨358, 288, 6, 6, 52⟩,
  ⟨358, 290, 4, 6, 62⟩,
  ⟨358, 292, 4, 6, 56⟩,
  ⟨358, 320, 6, 6, 52⟩,
  ⟨358, 322, 6, 6, 62⟩,
  ⟨358, 324, 4, 6, 62⟩,
  ⟨359, 1, 4, 6, 34⟩,
  ⟨359, 2, 4, 6, 34⟩,
  ⟨359, 4, 4, 4, 36⟩,
  ⟨359, 5, 4, 6, 52⟩,
  ⟨359, 32, 4, 4, 36⟩,
  ⟨359, 33, 4, 6, 52⟩,
  ⟨359, 34, 4, 6, 52⟩,
  ⟨359, 36, 4, 6, 52⟩,
  ⟨359, 37, 3, 6, 64⟩,
  ⟨359, 64, 6, 4, 34⟩,
  ⟨359, 65, 4, 6, 52⟩,
  ⟨359, 66, 4, 6, 52⟩,
  ⟨359, 68, 4, 4, 54⟩,
  ⟨359, 69, 4, 6, 64⟩,
  ⟨359, 256, 6, 4, 34⟩,
  ⟨359, 258, 4, 6, 52⟩,
  ⟨359, 260, 4, 4, 54⟩,
  ⟨359, 288, 4, 4, 54⟩,
  ⟨359, 290, 4, 6, 64⟩,
  ⟨359, 292, 4, 6, 62⟩,
  ⟨359, 320, 4, 4, 56⟩,
  ⟨359, 322, 4, 6, 66⟩,
  ⟨359, 324, 4, 6, 66⟩,
  ⟨360, 8, 6, 6, 28⟩,
  ⟨360, 32, 6, 6, 28⟩,
  ⟨360, 40, 6, 8, 42⟩,
  ⟨360, 64, 6, 6, 28⟩,
  ⟨360, 72, 6, 6, 40⟩,
  ⟨360, 256, 6, 6, 28⟩,
  ⟨360, 264, 6, 6, 40⟩,
  ⟨360, 288, 6, 6, 40⟩,
  ⟨360, 296, 6, 8, 44⟩,
  ⟨360, 320, 6, 8, 42⟩,
  ⟨360, 328, 6, 8, 44⟩]

theorem erdos1011PriceS9A4L9Range356Keys : erdos1011PriceS9A4L9Range356Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range356Domain 356 5 := by decide +kernel

theorem erdos1011PriceS9A4L9Range356Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range356Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range356 {R J : Nat}
    (hR : 356 ≤ R ∧ R < 361) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range356Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range356Keys erdos1011PriceS9A4L9Range356Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range356
