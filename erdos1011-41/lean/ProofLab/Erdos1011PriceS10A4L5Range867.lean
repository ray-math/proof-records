import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range867Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range867Table : List Erdos1011PriceWitness := [
  ⟨867, 1, 6, 6, 44⟩,
  ⟨867, 2, 6, 6, 44⟩,
  ⟨867, 32, 6, 6, 44⟩,
  ⟨867, 33, 6, 8, 70⟩,
  ⟨867, 34, 6, 8, 70⟩,
  ⟨867, 64, 6, 6, 44⟩,
  ⟨867, 65, 6, 8, 70⟩,
  ⟨867, 66, 6, 8, 70⟩,
  ⟨867, 96, 6, 8, 68⟩,
  ⟨867, 97, 6, 8, 82⟩,
  ⟨867, 98, 6, 8, 82⟩,
  ⟨867, 256, 6, 6, 44⟩,
  ⟨867, 257, 6, 8, 70⟩,
  ⟨867, 258, 6, 8, 70⟩,
  ⟨867, 288, 6, 8, 68⟩,
  ⟨867, 289, 6, 8, 82⟩,
  ⟨867, 290, 6, 8, 82⟩,
  ⟨867, 320, 6, 8, 68⟩,
  ⟨867, 321, 6, 8, 82⟩,
  ⟨867, 322, 6, 8, 82⟩,
  ⟨867, 352, 4, 8, 80⟩,
  ⟨867, 353, 4, 8, 80⟩,
  ⟨867, 354, 4, 8, 80⟩,
  ⟨867, 512, 6, 6, 44⟩,
  ⟨867, 513, 6, 8, 70⟩,
  ⟨867, 514, 6, 8, 70⟩,
  ⟨867, 544, 6, 8, 68⟩,
  ⟨867, 545, 6, 8, 82⟩,
  ⟨867, 546, 6, 8, 82⟩,
  ⟨867, 576, 6, 8, 68⟩,
  ⟨867, 577, 6, 8, 82⟩,
  ⟨867, 578, 6, 8, 82⟩,
  ⟨867, 608, 4, 8, 80⟩,
  ⟨867, 609, 4, 8, 80⟩,
  ⟨867, 610, 4, 8, 80⟩,
  ⟨867, 768, 6, 8, 68⟩,
  ⟨867, 769, 6, 8, 82⟩,
  ⟨867, 770, 6, 8, 82⟩,
  ⟨867, 800, 4, 8, 80⟩,
  ⟨867, 801, 4, 8, 80⟩,
  ⟨867, 802, 4, 8, 80⟩,
  ⟨867, 832, 4, 8, 80⟩,
  ⟨867, 833, 4, 8, 80⟩,
  ⟨867, 834, 4, 8, 80⟩,
  ⟨867, 864, 4, 8, 72⟩,
  ⟨868, 4, 8, 6, 38⟩,
  ⟨868, 32, 8, 8, 40⟩,
  ⟨868, 36, 8, 8, 64⟩,
  ⟨868, 64, 8, 8, 40⟩,
  ⟨868, 68, 8, 8, 64⟩,
  ⟨868, 96, 6, 8, 64⟩,
  ⟨868, 100, 6, 8, 72⟩,
  ⟨868, 256, 8, 8, 40⟩,
  ⟨868, 260, 8, 8, 64⟩,
  ⟨868, 288, 6, 8, 64⟩,
  ⟨868, 292, 6, 8, 72⟩,
  ⟨868, 320, 6, 8, 64⟩,
  ⟨868, 324, 6, 8, 72⟩,
  ⟨868, 352, 6, 8, 66⟩,
  ⟨868, 356, 6, 8, 62⟩,
  ⟨868, 512, 8, 8, 40⟩,
  ⟨868, 516, 8, 8, 64⟩,
  ⟨868, 544, 6, 8, 64⟩,
  ⟨868, 548, 6, 8, 72⟩,
  ⟨868, 576, 6, 8, 64⟩,
  ⟨868, 580, 6, 8, 72⟩,
  ⟨868, 608, 6, 8, 66⟩,
  ⟨868, 612, 6, 8, 62⟩,
  ⟨868, 768, 6, 8, 64⟩,
  ⟨868, 772, 6, 8, 72⟩,
  ⟨868, 800, 6, 8, 66⟩,
  ⟨868, 804, 6, 8, 62⟩,
  ⟨868, 832, 6, 8, 66⟩,
  ⟨868, 836, 6, 8, 62⟩,
  ⟨868, 864, 4, 8, 52⟩]

theorem erdos1011PriceS10A4L5Range867Keys : erdos1011PriceS10A4L5Range867Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range867Domain 867 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range867Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range867Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range867 {R J : Nat}
    (hR : 867 ≤ R ∧ R < 869) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range867Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range867Keys erdos1011PriceS10A4L5Range867Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range867
