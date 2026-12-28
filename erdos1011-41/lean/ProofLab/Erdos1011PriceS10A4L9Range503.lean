import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range503Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range503Table : List Erdos1011PriceWitness := [
  ⟨503, 1, 4, 4, 44⟩,
  ⟨503, 2, 4, 4, 44⟩,
  ⟨503, 4, 4, 2, 44⟩,
  ⟨503, 5, 4, 4, 70⟩,
  ⟨503, 16, 4, 2, 44⟩,
  ⟨503, 17, 4, 4, 70⟩,
  ⟨503, 18, 4, 4, 70⟩,
  ⟨503, 20, 4, 4, 70⟩,
  ⟨503, 21, 4, 6, 90⟩,
  ⟨503, 32, 4, 4, 44⟩,
  ⟨503, 33, 4, 6, 70⟩,
  ⟨503, 34, 4, 6, 70⟩,
  ⟨503, 36, 4, 4, 70⟩,
  ⟨503, 37, 4, 6, 90⟩,
  ⟨503, 64, 4, 4, 44⟩,
  ⟨503, 65, 4, 6, 70⟩,
  ⟨503, 66, 4, 6, 70⟩,
  ⟨503, 68, 4, 4, 70⟩,
  ⟨503, 69, 4, 6, 90⟩,
  ⟨503, 80, 4, 4, 70⟩,
  ⟨503, 81, 4, 6, 90⟩,
  ⟨503, 82, 4, 6, 90⟩,
  ⟨503, 84, 4, 6, 90⟩,
  ⟨503, 85, 4, 8, 104⟩,
  ⟨503, 128, 4, 4, 44⟩,
  ⟨503, 129, 4, 6, 70⟩,
  ⟨503, 130, 4, 6, 70⟩,
  ⟨503, 132, 4, 4, 70⟩,
  ⟨503, 133, 4, 6, 90⟩,
  ⟨503, 144, 4, 4, 70⟩,
  ⟨503, 145, 4, 6, 90⟩,
  ⟨503, 146, 4, 6, 90⟩,
  ⟨503, 148, 4, 6, 90⟩,
  ⟨503, 149, 4, 8, 104⟩,
  ⟨503, 160, 4, 6, 70⟩,
  ⟨503, 161, 4, 8, 90⟩,
  ⟨503, 162, 3, 8, 90⟩,
  ⟨503, 164, 4, 6, 90⟩,
  ⟨503, 165, 3, 8, 102⟩,
  ⟨503, 256, 4, 4, 44⟩,
  ⟨503, 258, 4, 6, 70⟩,
  ⟨503, 260, 4, 4, 70⟩,
  ⟨503, 272, 4, 4, 70⟩,
  ⟨503, 274, 4, 6, 90⟩,
  ⟨503, 276, 4, 6, 90⟩,
  ⟨503, 288, 4, 6, 70⟩,
  ⟨503, 290, 3, 8, 90⟩,
  ⟨503, 292, 4, 6, 90⟩,
  ⟨503, 320, 4, 6, 70⟩,
  ⟨503, 322, 4, 8, 90⟩,
  ⟨503, 324, 4, 6, 90⟩,
  ⟨503, 336, 4, 6, 90⟩,
  ⟨503, 338, 3, 8, 102⟩,
  ⟨503, 340, 4, 8, 104⟩,
  ⟨504, 8, 6, 6, 44⟩,
  ⟨504, 16, 6, 6, 44⟩,
  ⟨504, 32, 6, 6, 44⟩,
  ⟨504, 40, 6, 8, 70⟩,
  ⟨504, 64, 6, 6, 44⟩,
  ⟨504, 72, 6, 8, 70⟩,
  ⟨504, 80, 6, 8, 68⟩,
  ⟨504, 128, 6, 6, 44⟩,
  ⟨504, 136, 6, 8, 70⟩,
  ⟨504, 144, 6, 8, 68⟩,
  ⟨504, 160, 6, 8, 68⟩,
  ⟨504, 168, 6, 8, 82⟩,
  ⟨504, 256, 6, 6, 44⟩,
  ⟨504, 264, 6, 6, 70⟩,
  ⟨504, 272, 6, 8, 70⟩,
  ⟨504, 288, 6, 8, 70⟩,
  ⟨504, 296, 6, 8, 84⟩,
  ⟨504, 320, 6, 8, 70⟩,
  ⟨504, 328, 6, 8, 84⟩,
  ⟨504, 336, 6, 8, 82⟩]

theorem erdos1011PriceS10A4L9Range503Keys : erdos1011PriceS10A4L9Range503Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range503Domain 503 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range503Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range503Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range503 {R J : Nat}
    (hR : 503 ≤ R ∧ R < 505) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range503Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range503Keys erdos1011PriceS10A4L9Range503Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range503
