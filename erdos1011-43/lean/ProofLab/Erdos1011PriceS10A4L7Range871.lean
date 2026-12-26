import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range871Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range871Table : List Erdos1011PriceWitness := [
  ⟨871, 1, 6, 6, 42⟩,
  ⟨871, 2, 6, 6, 42⟩,
  ⟨871, 4, 6, 4, 42⟩,
  ⟨871, 5, 4, 6, 72⟩,
  ⟨871, 32, 6, 4, 42⟩,
  ⟨871, 33, 4, 6, 72⟩,
  ⟨871, 34, 4, 6, 72⟩,
  ⟨871, 36, 4, 6, 72⟩,
  ⟨871, 37, 4, 6, 88⟩,
  ⟨871, 64, 6, 6, 42⟩,
  ⟨871, 66, 4, 6, 72⟩,
  ⟨871, 68, 4, 6, 72⟩,
  ⟨871, 256, 6, 6, 42⟩,
  ⟨871, 257, 4, 6, 72⟩,
  ⟨871, 258, 4, 6, 72⟩,
  ⟨871, 260, 4, 6, 72⟩,
  ⟨871, 261, 4, 8, 86⟩,
  ⟨871, 288, 4, 6, 72⟩,
  ⟨871, 289, 4, 8, 86⟩,
  ⟨871, 290, 4, 8, 86⟩,
  ⟨871, 292, 4, 6, 88⟩,
  ⟨871, 293, 4, 8, 92⟩,
  ⟨871, 320, 4, 6, 72⟩,
  ⟨871, 322, 4, 8, 84⟩,
  ⟨871, 324, 4, 8, 86⟩,
  ⟨871, 512, 6, 6, 42⟩,
  ⟨871, 513, 4, 6, 72⟩,
  ⟨871, 514, 4, 6, 72⟩,
  ⟨871, 516, 4, 6, 72⟩,
  ⟨871, 517, 4, 8, 86⟩,
  ⟨871, 544, 4, 6, 72⟩,
  ⟨871, 545, 4, 8, 86⟩,
  ⟨871, 546, 4, 8, 86⟩,
  ⟨871, 548, 4, 6, 88⟩,
  ⟨871, 549, 4, 8, 92⟩,
  ⟨871, 576, 4, 6, 72⟩,
  ⟨871, 578, 4, 8, 84⟩,
  ⟨871, 580, 4, 8, 86⟩,
  ⟨871, 768, 4, 6, 72⟩,
  ⟨871, 769, 4, 8, 84⟩,
  ⟨871, 770, 4, 8, 84⟩,
  ⟨871, 772, 4, 8, 86⟩,
  ⟨871, 773, 4, 8, 90⟩,
  ⟨871, 800, 4, 8, 86⟩,
  ⟨871, 801, 4, 8, 90⟩,
  ⟨871, 802, 4, 8, 90⟩,
  ⟨871, 804, 4, 8, 92⟩,
  ⟨871, 832, 4, 8, 84⟩,
  ⟨871, 834, 4, 8, 88⟩,
  ⟨871, 836, 4, 8, 90⟩,
  ⟨872, 8, 8, 6, 38⟩,
  ⟨872, 32, 8, 6, 40⟩,
  ⟨872, 40, 8, 8, 64⟩,
  ⟨872, 64, 8, 8, 40⟩,
  ⟨872, 72, 8, 8, 64⟩,
  ⟨872, 256, 8, 8, 40⟩,
  ⟨872, 264, 8, 8, 64⟩,
  ⟨872, 288, 8, 8, 64⟩,
  ⟨872, 296, 8, 8, 72⟩,
  ⟨872, 320, 6, 8, 64⟩,
  ⟨872, 328, 6, 8, 72⟩,
  ⟨872, 512, 8, 8, 40⟩,
  ⟨872, 520, 8, 8, 64⟩,
  ⟨872, 544, 8, 8, 64⟩,
  ⟨872, 552, 8, 8, 72⟩,
  ⟨872, 576, 6, 8, 64⟩,
  ⟨872, 584, 6, 8, 72⟩,
  ⟨872, 768, 6, 8, 58⟩,
  ⟨872, 776, 6, 8, 66⟩,
  ⟨872, 800, 6, 8, 64⟩,
  ⟨872, 808, 6, 8, 60⟩,
  ⟨872, 832, 6, 8, 62⟩,
  ⟨872, 840, 6, 8, 58⟩]

theorem erdos1011PriceS10A4L7Range871Keys : erdos1011PriceS10A4L7Range871Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range871Domain 871 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range871Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range871Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range871 {R J : Nat}
    (hR : 871 ≤ R ∧ R < 873) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range871Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range871Keys erdos1011PriceS10A4L7Range871Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range871
