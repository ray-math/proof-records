import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range504Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range504Table : List Erdos1011PriceWitness := [
  ⟨504, 8, 6, 6, 44⟩,
  ⟨504, 16, 6, 6, 44⟩,
  ⟨504, 32, 6, 6, 44⟩,
  ⟨504, 40, 6, 8, 70⟩,
  ⟨504, 64, 6, 6, 44⟩,
  ⟨504, 72, 6, 6, 70⟩,
  ⟨504, 80, 6, 8, 70⟩,
  ⟨504, 128, 6, 6, 44⟩,
  ⟨504, 136, 6, 8, 70⟩,
  ⟨504, 144, 6, 8, 68⟩,
  ⟨504, 160, 6, 8, 68⟩,
  ⟨504, 168, 6, 8, 82⟩,
  ⟨504, 192, 6, 8, 70⟩,
  ⟨504, 200, 6, 8, 84⟩,
  ⟨504, 208, 6, 8, 82⟩,
  ⟨504, 256, 6, 6, 44⟩,
  ⟨504, 264, 6, 8, 70⟩,
  ⟨504, 272, 6, 8, 68⟩,
  ⟨504, 288, 6, 8, 68⟩,
  ⟨504, 296, 6, 8, 82⟩,
  ⟨504, 320, 6, 8, 70⟩,
  ⟨504, 328, 6, 8, 84⟩,
  ⟨504, 336, 6, 8, 82⟩,
  ⟨504, 384, 6, 8, 68⟩,
  ⟨504, 392, 6, 8, 82⟩,
  ⟨504, 400, 4, 8, 80⟩,
  ⟨504, 416, 4, 8, 80⟩,
  ⟨504, 424, 4, 8, 80⟩,
  ⟨504, 448, 6, 8, 82⟩,
  ⟨504, 456, 6, 8, 84⟩,
  ⟨504, 464, 4, 8, 80⟩]

theorem erdos1011PriceS10A4L7Range504Keys : erdos1011PriceS10A4L7Range504Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range504Domain 504 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range504Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range504Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range504 {R J : Nat}
    (hR : 504 ≤ R ∧ R < 505) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range504Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range504Keys erdos1011PriceS10A4L7Range504Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range504
