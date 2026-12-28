import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range1000Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range1000Table : List Erdos1011PriceWitness := [
  ⟨1000, 8, 6, 4, 40⟩,
  ⟨1000, 32, 6, 4, 42⟩,
  ⟨1000, 40, 6, 6, 66⟩,
  ⟨1000, 64, 6, 6, 42⟩,
  ⟨1000, 72, 6, 6, 66⟩,
  ⟨1000, 128, 6, 6, 42⟩,
  ⟨1000, 136, 6, 6, 66⟩,
  ⟨1000, 160, 6, 6, 68⟩,
  ⟨1000, 168, 6, 8, 82⟩,
  ⟨1000, 256, 6, 6, 42⟩,
  ⟨1000, 264, 6, 6, 66⟩,
  ⟨1000, 288, 6, 6, 66⟩,
  ⟨1000, 296, 6, 6, 80⟩,
  ⟨1000, 320, 6, 8, 68⟩,
  ⟨1000, 328, 6, 8, 82⟩,
  ⟨1000, 512, 6, 6, 42⟩,
  ⟨1000, 520, 6, 6, 66⟩,
  ⟨1000, 544, 6, 6, 68⟩,
  ⟨1000, 552, 6, 8, 82⟩,
  ⟨1000, 576, 4, 8, 66⟩,
  ⟨1000, 584, 4, 8, 78⟩,
  ⟨1000, 640, 4, 8, 66⟩,
  ⟨1000, 648, 4, 8, 78⟩,
  ⟨1000, 672, 4, 8, 76⟩,
  ⟨1000, 680, 4, 8, 80⟩,
  ⟨1000, 768, 6, 8, 68⟩,
  ⟨1000, 776, 6, 8, 82⟩,
  ⟨1000, 800, 6, 8, 82⟩,
  ⟨1000, 808, 6, 8, 84⟩,
  ⟨1000, 832, 4, 8, 74⟩,
  ⟨1000, 840, 4, 8, 78⟩]

theorem erdos1011PriceS10A4L9Range1000Keys : erdos1011PriceS10A4L9Range1000Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range1000Domain 1000 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range1000Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range1000Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range1000 {R J : Nat}
    (hR : 1000 ≤ R ∧ R < 1001) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range1000Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range1000Keys erdos1011PriceS10A4L9Range1000Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range1000
