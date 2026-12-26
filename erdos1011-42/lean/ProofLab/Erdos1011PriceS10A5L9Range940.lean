import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range940Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range940Table : List Erdos1011PriceWitness := [
  ⟨940, 4, 6, 6, 44⟩,
  ⟨940, 8, 6, 6, 44⟩,
  ⟨940, 32, 6, 4, 42⟩,
  ⟨940, 36, 6, 6, 68⟩,
  ⟨940, 40, 6, 6, 68⟩,
  ⟨940, 128, 6, 6, 44⟩,
  ⟨940, 132, 6, 6, 70⟩,
  ⟨940, 136, 6, 6, 68⟩,
  ⟨940, 160, 6, 6, 68⟩,
  ⟨940, 164, 6, 6, 84⟩,
  ⟨940, 168, 6, 6, 84⟩,
  ⟨940, 256, 6, 6, 44⟩,
  ⟨940, 260, 6, 8, 68⟩,
  ⟨940, 264, 6, 6, 70⟩,
  ⟨940, 288, 6, 6, 68⟩,
  ⟨940, 292, 6, 6, 82⟩,
  ⟨940, 296, 6, 6, 84⟩,
  ⟨940, 512, 6, 8, 42⟩,
  ⟨940, 516, 4, 8, 68⟩,
  ⟨940, 520, 6, 8, 68⟩,
  ⟨940, 544, 6, 6, 68⟩,
  ⟨940, 548, 4, 8, 80⟩,
  ⟨940, 552, 6, 8, 82⟩,
  ⟨940, 640, 6, 8, 68⟩,
  ⟨940, 644, 4, 8, 78⟩,
  ⟨940, 648, 4, 8, 80⟩,
  ⟨940, 672, 6, 8, 82⟩,
  ⟨940, 676, 4, 8, 84⟩,
  ⟨940, 680, 4, 8, 88⟩,
  ⟨940, 768, 4, 8, 68⟩,
  ⟨940, 772, 4, 8, 74⟩,
  ⟨940, 776, 4, 8, 78⟩,
  ⟨940, 800, 4, 8, 80⟩,
  ⟨940, 804, 4, 8, 78⟩,
  ⟨940, 808, 4, 8, 84⟩]

theorem erdos1011PriceS10A5L9Range940Keys : erdos1011PriceS10A5L9Range940Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range940Domain 940 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range940Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range940Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range940 {R J : Nat}
    (hR : 940 ≤ R ∧ R < 941) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range940Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range940Keys erdos1011PriceS10A5L9Range940Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range940
