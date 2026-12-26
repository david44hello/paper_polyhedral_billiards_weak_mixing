-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.GeodesicCommutation

/-!
# Radial mollification and differentiation along geodesics

The averaging cutoff is imposed at twice the radius used for convolution.
This leaves space to apply the weak gradient identity to a smooth test field
after truncation. The shift and the geodesic derivative commute with the
spatial convolution in the region used by the orbit average.
-/
