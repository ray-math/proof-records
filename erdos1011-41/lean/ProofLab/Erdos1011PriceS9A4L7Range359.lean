import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range359Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range359Table : List Erdos1011PriceWitness := [
  ⟨359, 1, 6, 6, 36⟩,
  ⟨359, 2, 6, 6, 36⟩,
  ⟨359, 4, 6, 4, 36⟩,
  ⟨359, 5, 4, 6, 60⟩,
  ⟨359, 32, 6, 4, 36⟩,
  ⟨359, 33, 4, 6, 60⟩,
  ⟨359, 34, 4, 6, 60⟩,
  ⟨359, 36, 4, 6, 60⟩,
  ⟨359, 37, 4, 6, 72⟩,
  ⟨359, 64, 6, 6, 36⟩,
  ⟨359, 66, 4, 6, 60⟩,
  ⟨359, 68, 4, 6, 60⟩,
  ⟨359, 256, 6, 6, 36⟩,
  ⟨359, 257, 4, 6, 60⟩,
  ⟨359, 258, 4, 6, 60⟩,
  ⟨359, 260, 4, 6, 60⟩,
  ⟨359, 261, 4, 8, 70⟩,
  ⟨359, 288, 4, 6, 60⟩,
  ⟨359, 289, 4, 8, 70⟩,
  ⟨359, 290, 4, 8, 70⟩,
  ⟨359, 292, 4, 6, 72⟩,
  ⟨359, 293, 4, 8, 72⟩,
  ⟨359, 320, 4, 6, 60⟩,
  ⟨359, 322, 4, 8, 68⟩,
  ⟨359, 324, 4, 8, 70⟩,
  ⟨360, 8, 8, 6, 30⟩,
  ⟨360, 32, 8, 6, 32⟩,
  ⟨360, 40, 8, 8, 48⟩,
  ⟨360, 64, 8, 8, 32⟩,
  ⟨360, 72, 8, 8, 48⟩,
  ⟨360, 256, 6, 8, 32⟩,
  ⟨360, 264, 6, 8, 46⟩,
  ⟨360, 288, 6, 8, 44⟩,
  ⟨360, 296, 6, 8, 46⟩,
  ⟨360, 320, 6, 8, 42⟩,
  ⟨360, 328, 6, 8, 44⟩,
  ⟨361, 1, 6, 6, 40⟩,
  ⟨361, 8, 8, 4, 38⟩,
  ⟨361, 9, 6, 6, 58⟩,
  ⟨361, 32, 8, 6, 38⟩,
  ⟨361, 33, 6, 6, 60⟩,
  ⟨361, 40, 6, 6, 60⟩,
  ⟨361, 41, 6, 8, 68⟩,
  ⟨361, 64, 6, 8, 38⟩,
  ⟨361, 72, 6, 8, 58⟩,
  ⟨361, 256, 6, 8, 38⟩,
  ⟨361, 257, 6, 8, 56⟩,
  ⟨361, 264, 6, 8, 58⟩,
  ⟨361, 265, 6, 8, 64⟩,
  ⟨361, 288, 6, 8, 58⟩,
  ⟨361, 289, 6, 8, 64⟩,
  ⟨361, 296, 6, 8, 66⟩,
  ⟨361, 297, 6, 8, 60⟩,
  ⟨361, 320, 6, 8, 54⟩,
  ⟨361, 328, 4, 8, 62⟩,
  ⟨362, 2, 8, 4, 38⟩,
  ⟨362, 8, 8, 4, 38⟩,
  ⟨362, 10, 6, 6, 60⟩,
  ⟨362, 32, 8, 6, 40⟩,
  ⟨362, 34, 6, 6, 60⟩,
  ⟨362, 40, 6, 6, 62⟩,
  ⟨362, 42, 6, 6, 70⟩,
  ⟨362, 64, 8, 6, 40⟩,
  ⟨362, 66, 6, 6, 62⟩,
  ⟨362, 72, 6, 6, 60⟩,
  ⟨362, 74, 6, 6, 70⟩,
  ⟨362, 256, 6, 8, 36⟩,
  ⟨362, 258, 6, 8, 56⟩,
  ⟨362, 264, 6, 8, 56⟩,
  ⟨362, 266, 6, 8, 64⟩,
  ⟨362, 288, 4, 8, 54⟩,
  ⟨362, 290, 4, 8, 60⟩,
  ⟨362, 296, 4, 8, 60⟩,
  ⟨362, 298, 4, 8, 58⟩,
  ⟨362, 320, 4, 8, 54⟩,
  ⟨362, 322, 4, 8, 60⟩,
  ⟨362, 328, 4, 8, 60⟩,
  ⟨362, 330, 4, 8, 58⟩]

theorem erdos1011PriceS9A4L7Range359Keys : erdos1011PriceS9A4L7Range359Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range359Domain 359 4 := by decide +kernel

theorem erdos1011PriceS9A4L7Range359Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range359Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range359 {R J : Nat}
    (hR : 359 ≤ R ∧ R < 363) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range359Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range359Keys erdos1011PriceS9A4L7Range359Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range359
