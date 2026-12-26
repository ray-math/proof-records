import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range700Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range700Table : List Erdos1011PriceWitness := [
  ⟨700, 4, 6, 6, 44⟩,
  ⟨700, 8, 6, 6, 44⟩,
  ⟨700, 16, 6, 6, 44⟩,
  ⟨700, 20, 6, 8, 70⟩,
  ⟨700, 32, 6, 6, 44⟩,
  ⟨700, 36, 6, 6, 70⟩,
  ⟨700, 40, 6, 8, 70⟩,
  ⟨700, 128, 6, 6, 44⟩,
  ⟨700, 132, 6, 8, 70⟩,
  ⟨700, 136, 6, 8, 68⟩,
  ⟨700, 144, 6, 8, 68⟩,
  ⟨700, 148, 6, 8, 82⟩,
  ⟨700, 160, 6, 8, 70⟩,
  ⟨700, 164, 6, 8, 84⟩,
  ⟨700, 168, 6, 8, 82⟩,
  ⟨700, 512, 6, 6, 44⟩,
  ⟨700, 516, 6, 8, 70⟩,
  ⟨700, 520, 6, 8, 68⟩,
  ⟨700, 528, 6, 8, 68⟩,
  ⟨700, 532, 6, 8, 82⟩,
  ⟨700, 544, 6, 8, 70⟩,
  ⟨700, 548, 6, 8, 84⟩,
  ⟨700, 552, 6, 8, 82⟩,
  ⟨700, 640, 6, 8, 68⟩,
  ⟨700, 644, 6, 8, 82⟩,
  ⟨700, 648, 4, 8, 80⟩,
  ⟨700, 656, 4, 8, 80⟩,
  ⟨700, 660, 4, 8, 80⟩,
  ⟨700, 672, 6, 8, 82⟩,
  ⟨700, 676, 6, 8, 84⟩,
  ⟨700, 680, 4, 8, 80⟩]

theorem erdos1011PriceS10A4L7Range700Keys : erdos1011PriceS10A4L7Range700Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range700Domain 700 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range700Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range700Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range700 {R J : Nat}
    (hR : 700 ≤ R ∧ R < 701) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range700Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range700Keys erdos1011PriceS10A4L7Range700Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range700
