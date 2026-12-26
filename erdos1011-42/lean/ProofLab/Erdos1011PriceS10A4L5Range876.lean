import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range876Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range876Table : List Erdos1011PriceWitness := [
  ⟨876, 4, 6, 6, 44⟩,
  ⟨876, 8, 6, 6, 44⟩,
  ⟨876, 32, 6, 6, 44⟩,
  ⟨876, 36, 6, 8, 70⟩,
  ⟨876, 40, 6, 8, 70⟩,
  ⟨876, 64, 6, 6, 44⟩,
  ⟨876, 68, 6, 8, 70⟩,
  ⟨876, 72, 6, 8, 70⟩,
  ⟨876, 96, 6, 8, 68⟩,
  ⟨876, 100, 6, 8, 82⟩,
  ⟨876, 104, 6, 8, 82⟩,
  ⟨876, 256, 6, 6, 44⟩,
  ⟨876, 260, 6, 8, 70⟩,
  ⟨876, 264, 6, 8, 70⟩,
  ⟨876, 288, 6, 8, 68⟩,
  ⟨876, 292, 6, 8, 82⟩,
  ⟨876, 296, 6, 8, 82⟩,
  ⟨876, 320, 6, 8, 68⟩,
  ⟨876, 324, 6, 8, 82⟩,
  ⟨876, 328, 6, 8, 82⟩,
  ⟨876, 352, 4, 8, 80⟩,
  ⟨876, 356, 4, 8, 80⟩,
  ⟨876, 360, 4, 8, 80⟩,
  ⟨876, 512, 6, 6, 44⟩,
  ⟨876, 516, 6, 8, 70⟩,
  ⟨876, 520, 6, 8, 70⟩,
  ⟨876, 544, 6, 8, 68⟩,
  ⟨876, 548, 6, 8, 82⟩,
  ⟨876, 552, 6, 8, 82⟩,
  ⟨876, 576, 6, 8, 68⟩,
  ⟨876, 580, 6, 8, 82⟩,
  ⟨876, 584, 6, 8, 82⟩,
  ⟨876, 608, 4, 8, 80⟩,
  ⟨876, 612, 4, 8, 80⟩,
  ⟨876, 616, 4, 8, 80⟩,
  ⟨876, 768, 6, 8, 68⟩,
  ⟨876, 772, 6, 8, 82⟩,
  ⟨876, 776, 6, 8, 82⟩,
  ⟨876, 800, 4, 8, 80⟩,
  ⟨876, 804, 4, 8, 80⟩,
  ⟨876, 808, 4, 8, 80⟩,
  ⟨876, 832, 4, 8, 80⟩,
  ⟨876, 836, 4, 8, 80⟩,
  ⟨876, 840, 4, 8, 80⟩,
  ⟨876, 864, 4, 8, 72⟩]

theorem erdos1011PriceS10A4L5Range876Keys : erdos1011PriceS10A4L5Range876Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range876Domain 876 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range876Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range876Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range876 {R J : Nat}
    (hR : 876 ≤ R ∧ R < 877) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range876Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range876Keys erdos1011PriceS10A4L5Range876Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range876
