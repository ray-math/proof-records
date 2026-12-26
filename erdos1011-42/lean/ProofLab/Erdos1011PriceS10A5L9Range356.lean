import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range356Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range356Table : List Erdos1011PriceWitness := [
  ⟨356, 4, 8, 8, 38⟩,
  ⟨356, 32, 8, 10, 36⟩,
  ⟨356, 36, 8, 10, 52⟩,
  ⟨356, 64, 8, 8, 38⟩,
  ⟨356, 68, 8, 8, 56⟩,
  ⟨356, 256, 8, 8, 38⟩,
  ⟨356, 260, 8, 8, 54⟩,
  ⟨356, 288, 8, 10, 54⟩,
  ⟨356, 292, 8, 10, 54⟩,
  ⟨356, 320, 8, 8, 58⟩,
  ⟨356, 324, 8, 10, 58⟩,
  ⟨357, 1, 8, 8, 42⟩,
  ⟨357, 4, 8, 6, 42⟩,
  ⟨357, 5, 8, 8, 68⟩,
  ⟨357, 32, 8, 8, 42⟩,
  ⟨357, 33, 6, 8, 66⟩,
  ⟨357, 36, 6, 8, 66⟩,
  ⟨357, 37, 6, 10, 74⟩,
  ⟨357, 64, 8, 8, 42⟩,
  ⟨357, 65, 8, 8, 66⟩,
  ⟨357, 68, 8, 8, 66⟩,
  ⟨357, 69, 8, 8, 78⟩,
  ⟨357, 256, 8, 8, 42⟩,
  ⟨357, 260, 8, 8, 66⟩,
  ⟨357, 288, 6, 8, 66⟩,
  ⟨357, 292, 6, 8, 72⟩,
  ⟨357, 320, 8, 8, 70⟩,
  ⟨357, 324, 8, 8, 80⟩,
  ⟨358, 2, 8, 8, 44⟩,
  ⟨358, 4, 8, 8, 44⟩,
  ⟨358, 32, 8, 8, 44⟩,
  ⟨358, 34, 8, 8, 70⟩,
  ⟨358, 36, 6, 10, 64⟩,
  ⟨358, 64, 8, 8, 44⟩,
  ⟨358, 66, 8, 8, 68⟩,
  ⟨358, 68, 8, 8, 70⟩,
  ⟨358, 256, 8, 6, 42⟩,
  ⟨358, 258, 8, 8, 68⟩,
  ⟨358, 260, 8, 8, 68⟩,
  ⟨358, 288, 8, 8, 68⟩,
  ⟨358, 290, 8, 8, 80⟩,
  ⟨358, 292, 6, 8, 74⟩,
  ⟨358, 320, 8, 8, 68⟩,
  ⟨358, 322, 8, 8, 80⟩,
  ⟨358, 324, 8, 8, 80⟩,
  ⟨359, 1, 6, 8, 46⟩,
  ⟨359, 2, 6, 8, 46⟩,
  ⟨359, 4, 6, 6, 48⟩,
  ⟨359, 5, 6, 8, 72⟩,
  ⟨359, 32, 6, 6, 48⟩,
  ⟨359, 33, 6, 8, 72⟩,
  ⟨359, 34, 6, 8, 72⟩,
  ⟨359, 36, 6, 8, 72⟩,
  ⟨359, 37, 6, 8, 88⟩,
  ⟨359, 64, 8, 6, 46⟩,
  ⟨359, 65, 6, 8, 72⟩,
  ⟨359, 66, 6, 8, 72⟩,
  ⟨359, 68, 6, 6, 74⟩,
  ⟨359, 69, 6, 8, 88⟩,
  ⟨359, 256, 8, 6, 46⟩,
  ⟨359, 258, 6, 8, 72⟩,
  ⟨359, 260, 6, 6, 74⟩,
  ⟨359, 288, 6, 6, 74⟩,
  ⟨359, 290, 6, 8, 88⟩,
  ⟨359, 292, 6, 8, 86⟩,
  ⟨359, 320, 6, 6, 76⟩,
  ⟨359, 322, 6, 8, 90⟩,
  ⟨359, 324, 6, 8, 90⟩,
  ⟨360, 8, 8, 8, 36⟩,
  ⟨360, 32, 8, 8, 36⟩,
  ⟨360, 40, 8, 10, 54⟩,
  ⟨360, 64, 8, 8, 36⟩,
  ⟨360, 72, 8, 8, 52⟩,
  ⟨360, 256, 8, 8, 36⟩,
  ⟨360, 264, 8, 8, 52⟩,
  ⟨360, 288, 8, 8, 52⟩,
  ⟨360, 296, 8, 10, 56⟩,
  ⟨360, 320, 8, 10, 54⟩,
  ⟨360, 328, 8, 10, 56⟩]

theorem erdos1011PriceS10A5L9Range356Keys : erdos1011PriceS10A5L9Range356Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range356Domain 356 5 := by decide +kernel

theorem erdos1011PriceS10A5L9Range356Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range356Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range356 {R J : Nat}
    (hR : 356 ≤ R ∧ R < 361) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range356Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range356Keys erdos1011PriceS10A5L9Range356Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range356
