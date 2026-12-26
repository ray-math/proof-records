import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range367Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range367Table : List Erdos1011PriceWitness := [
  ⟨367, 1, 6, 6, 48⟩,
  ⟨367, 2, 6, 6, 48⟩,
  ⟨367, 4, 6, 6, 48⟩,
  ⟨367, 5, 4, 8, 76⟩,
  ⟨367, 8, 6, 4, 48⟩,
  ⟨367, 9, 6, 6, 80⟩,
  ⟨367, 10, 6, 6, 80⟩,
  ⟨367, 32, 6, 4, 48⟩,
  ⟨367, 33, 6, 6, 80⟩,
  ⟨367, 34, 6, 6, 80⟩,
  ⟨367, 36, 6, 6, 80⟩,
  ⟨367, 37, 4, 8, 92⟩,
  ⟨367, 40, 6, 6, 80⟩,
  ⟨367, 41, 4, 8, 98⟩,
  ⟨367, 42, 4, 8, 100⟩,
  ⟨367, 64, 6, 4, 48⟩,
  ⟨367, 65, 6, 6, 80⟩,
  ⟨367, 66, 6, 6, 80⟩,
  ⟨367, 68, 6, 6, 80⟩,
  ⟨367, 69, 4, 8, 92⟩,
  ⟨367, 72, 6, 6, 78⟩,
  ⟨367, 73, 4, 8, 96⟩,
  ⟨367, 74, 4, 8, 98⟩,
  ⟨367, 256, 6, 4, 48⟩,
  ⟨367, 258, 6, 6, 80⟩,
  ⟨367, 260, 6, 6, 80⟩,
  ⟨367, 264, 6, 6, 78⟩,
  ⟨367, 266, 4, 8, 98⟩,
  ⟨367, 288, 6, 6, 78⟩,
  ⟨367, 290, 4, 8, 98⟩,
  ⟨367, 292, 4, 8, 96⟩,
  ⟨367, 296, 6, 6, 100⟩,
  ⟨367, 298, 4, 8, 108⟩,
  ⟨367, 320, 6, 6, 80⟩,
  ⟨367, 322, 4, 8, 100⟩,
  ⟨367, 324, 4, 8, 98⟩,
  ⟨367, 328, 6, 6, 100⟩,
  ⟨367, 330, 4, 8, 108⟩,
  ⟨368, 16, 8, 8, 40⟩,
  ⟨368, 32, 8, 10, 36⟩,
  ⟨368, 64, 10, 8, 38⟩,
  ⟨368, 80, 8, 8, 58⟩,
  ⟨368, 256, 10, 6, 38⟩,
  ⟨368, 272, 8, 8, 56⟩,
  ⟨368, 288, 8, 10, 54⟩,
  ⟨368, 320, 8, 8, 58⟩,
  ⟨368, 336, 8, 10, 60⟩,
  ⟨369, 1, 8, 8, 42⟩,
  ⟨369, 16, 8, 8, 42⟩,
  ⟨369, 17, 8, 8, 68⟩,
  ⟨369, 32, 8, 8, 42⟩,
  ⟨369, 33, 6, 10, 64⟩,
  ⟨369, 64, 8, 6, 42⟩,
  ⟨369, 65, 8, 8, 66⟩,
  ⟨369, 80, 8, 8, 66⟩,
  ⟨369, 81, 8, 8, 78⟩,
  ⟨369, 256, 8, 6, 42⟩,
  ⟨369, 272, 8, 8, 66⟩,
  ⟨369, 288, 6, 8, 66⟩,
  ⟨369, 320, 8, 8, 68⟩,
  ⟨369, 336, 8, 8, 80⟩,
  ⟨370, 2, 8, 6, 46⟩,
  ⟨370, 16, 8, 8, 46⟩,
  ⟨370, 18, 8, 8, 70⟩,
  ⟨370, 32, 8, 10, 44⟩,
  ⟨370, 34, 8, 10, 70⟩,
  ⟨370, 64, 8, 8, 46⟩,
  ⟨370, 66, 8, 8, 70⟩,
  ⟨370, 80, 8, 8, 72⟩,
  ⟨370, 82, 8, 8, 80⟩,
  ⟨370, 256, 8, 6, 44⟩,
  ⟨370, 258, 8, 6, 70⟩,
  ⟨370, 272, 8, 8, 70⟩,
  ⟨370, 274, 8, 8, 78⟩,
  ⟨370, 288, 8, 8, 70⟩,
  ⟨370, 290, 8, 10, 80⟩,
  ⟨370, 320, 8, 8, 70⟩,
  ⟨370, 322, 8, 8, 80⟩,
  ⟨370, 336, 8, 8, 82⟩,
  ⟨370, 338, 8, 10, 76⟩]

theorem erdos1011PriceS10A5L9Range367Keys : erdos1011PriceS10A5L9Range367Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range367Domain 367 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range367Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range367Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range367 {R J : Nat}
    (hR : 367 ≤ R ∧ R < 371) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range367Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range367Keys erdos1011PriceS10A5L9Range367Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range367
