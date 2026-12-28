import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range486Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range486Table : List Erdos1011PriceWitness := [
  ⟨486, 2, 6, 6, 44⟩,
  ⟨486, 4, 6, 6, 44⟩,
  ⟨486, 32, 6, 6, 44⟩,
  ⟨486, 34, 6, 8, 70⟩,
  ⟨486, 36, 6, 8, 70⟩,
  ⟨486, 64, 6, 6, 44⟩,
  ⟨486, 66, 6, 8, 70⟩,
  ⟨486, 68, 6, 8, 70⟩,
  ⟨486, 96, 6, 8, 68⟩,
  ⟨486, 98, 6, 8, 82⟩,
  ⟨486, 100, 6, 8, 82⟩,
  ⟨486, 128, 6, 6, 44⟩,
  ⟨486, 130, 6, 8, 70⟩,
  ⟨486, 132, 6, 8, 70⟩,
  ⟨486, 160, 6, 8, 68⟩,
  ⟨486, 162, 6, 8, 82⟩,
  ⟨486, 164, 6, 8, 82⟩,
  ⟨486, 192, 6, 8, 68⟩,
  ⟨486, 194, 6, 8, 82⟩,
  ⟨486, 196, 6, 8, 82⟩,
  ⟨486, 224, 4, 8, 80⟩,
  ⟨486, 226, 4, 8, 80⟩,
  ⟨486, 228, 4, 8, 80⟩,
  ⟨486, 256, 6, 6, 44⟩,
  ⟨486, 258, 6, 8, 70⟩,
  ⟨486, 260, 6, 8, 70⟩,
  ⟨486, 288, 6, 8, 68⟩,
  ⟨486, 290, 6, 8, 82⟩,
  ⟨486, 292, 6, 8, 82⟩,
  ⟨486, 320, 6, 8, 68⟩,
  ⟨486, 322, 6, 8, 82⟩,
  ⟨486, 324, 6, 8, 82⟩,
  ⟨486, 352, 4, 8, 80⟩,
  ⟨486, 354, 4, 8, 80⟩,
  ⟨486, 356, 4, 8, 80⟩,
  ⟨486, 384, 6, 8, 68⟩,
  ⟨486, 386, 6, 8, 82⟩,
  ⟨486, 388, 6, 8, 82⟩,
  ⟨486, 416, 4, 8, 80⟩,
  ⟨486, 418, 4, 8, 80⟩,
  ⟨486, 420, 4, 8, 80⟩,
  ⟨486, 448, 4, 8, 80⟩,
  ⟨486, 450, 4, 8, 80⟩,
  ⟨486, 452, 4, 8, 80⟩,
  ⟨486, 480, 4, 8, 72⟩]

theorem erdos1011PriceS10A4L5Range486Keys : erdos1011PriceS10A4L5Range486Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range486Domain 486 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range486Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range486Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range486 {R J : Nat}
    (hR : 486 ≤ R ∧ R < 487) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range486Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range486Keys erdos1011PriceS10A4L5Range486Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range486
