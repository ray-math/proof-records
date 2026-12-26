import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range965Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range965Table : List Erdos1011PriceWitness := [
  ⟨965, 1, 6, 4, 42⟩,
  ⟨965, 4, 6, 4, 40⟩,
  ⟨965, 5, 6, 6, 66⟩,
  ⟨965, 64, 6, 6, 42⟩,
  ⟨965, 68, 6, 6, 66⟩,
  ⟨965, 128, 6, 6, 42⟩,
  ⟨965, 129, 6, 6, 68⟩,
  ⟨965, 132, 6, 6, 66⟩,
  ⟨965, 133, 6, 8, 82⟩,
  ⟨965, 192, 6, 8, 68⟩,
  ⟨965, 196, 6, 8, 82⟩,
  ⟨965, 256, 6, 6, 42⟩,
  ⟨965, 257, 6, 6, 68⟩,
  ⟨965, 260, 6, 6, 66⟩,
  ⟨965, 261, 6, 8, 82⟩,
  ⟨965, 320, 6, 8, 68⟩,
  ⟨965, 324, 6, 8, 82⟩,
  ⟨965, 384, 4, 8, 66⟩,
  ⟨965, 385, 4, 8, 76⟩,
  ⟨965, 388, 4, 8, 78⟩,
  ⟨965, 389, 4, 8, 80⟩,
  ⟨965, 448, 4, 8, 74⟩,
  ⟨965, 452, 4, 8, 78⟩,
  ⟨965, 512, 6, 6, 42⟩,
  ⟨965, 513, 6, 6, 68⟩,
  ⟨965, 516, 6, 6, 66⟩,
  ⟨965, 517, 6, 8, 82⟩,
  ⟨965, 576, 6, 8, 68⟩,
  ⟨965, 580, 6, 8, 82⟩,
  ⟨965, 640, 4, 8, 66⟩,
  ⟨965, 641, 4, 8, 76⟩,
  ⟨965, 644, 4, 8, 78⟩,
  ⟨965, 645, 4, 8, 80⟩,
  ⟨965, 704, 4, 8, 74⟩,
  ⟨965, 708, 4, 8, 78⟩,
  ⟨965, 768, 4, 8, 66⟩,
  ⟨965, 769, 4, 8, 76⟩,
  ⟨965, 772, 4, 8, 78⟩,
  ⟨965, 773, 4, 8, 80⟩,
  ⟨965, 832, 4, 8, 74⟩,
  ⟨965, 836, 4, 8, 78⟩,
  ⟨965, 896, 4, 8, 66⟩,
  ⟨965, 897, 3, 8, 67⟩,
  ⟨965, 900, 4, 8, 70⟩,
  ⟨965, 960, 3, 8, 64⟩]

theorem erdos1011PriceS10A4L7Range965Keys : erdos1011PriceS10A4L7Range965Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range965Domain 965 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range965Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range965Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range965 {R J : Nat}
    (hR : 965 ≤ R ∧ R < 966) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range965Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range965Keys erdos1011PriceS10A4L7Range965Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range965
