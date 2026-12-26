import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range888Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range888Table : List Erdos1011PriceWitness := [
  ⟨888, 8, 6, 6, 44⟩,
  ⟨888, 16, 6, 6, 44⟩,
  ⟨888, 32, 6, 6, 44⟩,
  ⟨888, 40, 6, 8, 70⟩,
  ⟨888, 48, 6, 8, 70⟩,
  ⟨888, 64, 6, 6, 44⟩,
  ⟨888, 72, 6, 8, 70⟩,
  ⟨888, 80, 6, 8, 70⟩,
  ⟨888, 96, 6, 8, 68⟩,
  ⟨888, 104, 6, 8, 82⟩,
  ⟨888, 112, 6, 8, 82⟩,
  ⟨888, 256, 6, 6, 44⟩,
  ⟨888, 264, 6, 8, 70⟩,
  ⟨888, 272, 6, 8, 70⟩,
  ⟨888, 288, 6, 8, 68⟩,
  ⟨888, 296, 6, 8, 82⟩,
  ⟨888, 304, 6, 8, 82⟩,
  ⟨888, 320, 6, 8, 68⟩,
  ⟨888, 328, 6, 8, 82⟩,
  ⟨888, 336, 6, 8, 82⟩,
  ⟨888, 352, 4, 8, 80⟩,
  ⟨888, 360, 4, 8, 80⟩,
  ⟨888, 368, 4, 8, 80⟩,
  ⟨888, 512, 6, 6, 44⟩,
  ⟨888, 520, 6, 8, 70⟩,
  ⟨888, 528, 6, 8, 70⟩,
  ⟨888, 544, 6, 8, 68⟩,
  ⟨888, 552, 6, 8, 82⟩,
  ⟨888, 560, 6, 8, 82⟩,
  ⟨888, 576, 6, 8, 68⟩,
  ⟨888, 584, 6, 8, 82⟩,
  ⟨888, 592, 6, 8, 82⟩,
  ⟨888, 608, 4, 8, 80⟩,
  ⟨888, 616, 4, 8, 80⟩,
  ⟨888, 624, 4, 8, 80⟩,
  ⟨888, 768, 6, 8, 68⟩,
  ⟨888, 776, 6, 8, 82⟩,
  ⟨888, 784, 6, 8, 82⟩,
  ⟨888, 800, 4, 8, 80⟩,
  ⟨888, 808, 4, 8, 80⟩,
  ⟨888, 816, 4, 8, 80⟩,
  ⟨888, 832, 4, 8, 80⟩,
  ⟨888, 840, 4, 8, 80⟩,
  ⟨888, 848, 4, 8, 80⟩,
  ⟨888, 864, 4, 8, 72⟩]

theorem erdos1011PriceS10A4L5Range888Keys : erdos1011PriceS10A4L5Range888Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range888Domain 888 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range888Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range888Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range888 {R J : Nat}
    (hR : 888 ≤ R ∧ R < 889) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range888Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range888Keys erdos1011PriceS10A4L5Range888Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range888
